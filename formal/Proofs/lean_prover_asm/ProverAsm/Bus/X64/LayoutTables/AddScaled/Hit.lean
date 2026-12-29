module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.SearchKit
public import ProverAsm.Bus.X64.LayoutTables.Leaf
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: the key found

`fk_succ`: the entry `k` added into `fk f g k` is `fk f g (k + 1)`. `hitAt_of`: where the search
finds the entry's key, in a world with no spare block, the value's update gives it (`HitAt`).

The steps: `ff_step`, after the clone's `free`, to `v`; `fd_step`, found, to `v` (an empty key, no
clone) or the clone's `free` (then `ff`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

@[expose] public section

/-- **One more of `other`'s entries**: `fk f g (k + 1)` is the entry `k` added into `fk f g k`. -/
theorem fk_succ (f g : FormRs) {k : Nat} {m : List Nat} {c : E} (hk : g.terms[k]? = some (m, c)) :
    (fk f g (k + 1)).terms = entryAdd (fk f g k).terms m (1 * c) := by
  simp only [fk, FormRs.addScaled]
  rw [List.take_add_one, hk, Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- A node's edges: none at a leaf, one more than its keys above. -/
theorem edges_shape {d : DataMem} {h : Nat} {par : Option (BitVec 64 × Nat)} {a : BitVec 64}
    {ks : List KV} {es : List Node} (hn : NodeAt d h par (.mk a ks es)) :
    es = [] ∨ es.length = ks.length + 1 := by
  rw [NodeAt.eq_def] at hn
  rcases Nat.eq_zero_or_pos h with h0 | hp
  · exact .inl (hn.2.2.2.2.1 h0)
  · exact .inr (hn.2.2.2.2.2 hp).1

section
variable [Kraken.Labels] {rt : Runtime} {σ0 : RtState} {m0 : MachineData} {f g : FormRs}
  {tf tg : Option Node}

/-- **The key found**: in a world with no spare block, the search at `nd` finding the entry's key at
index 49 gives the value's update (`HitAt`). -/
theorem hitAt_of {t : Node} {h k : Nat} {kb : Buf} {m : List Nat} {c : E} {g' : Nat → BitVec 64}
    {d : MachineData} {σ : RtState} {T nd : Node} {ctx : Path} {hl : Nat}
    (hG : Got m0 g tg t h k kb m c g') (hW : World rt σ0 m0 tf σ (fk f g k) (some T) [] d)
    (hA : Around T m ctx nd) (hPS : PathShape hl ctx) {dn : DataMem}
    (hn : NodeAt dn hl (ctx.head?.map fun q ↦ (q.1.addr, q.2)) nd)
    (h30 : g' 30 = nd.addr) (hf : findKey m nd.keys = ((g' 49).toNat, true)) :
    HitAt rt σ0 m0 f g tf tg t h k c T ctx nd g' d := by
  obtain ⟨-, -, hfa, hso, -⟩ := id hW
  obtain ⟨-, -, -, -, -, hTe⟩ := hfa
  have hT : TermsSorted T.entries := by rw [hTe]; exact hso
  have hsh : ∃ hl, PathShape hl ctx ∧ Shape hl nd := ⟨hl, hPS, shape_of_nodeAt hn⟩
  obtain ⟨a, ks, es⟩ := nd
  obtain ⟨-, -, f3, f4⟩ := findKey_spec m ks
  have hks : Node.keys (.mk a ks es) = ks := rfl
  rw [hks] at hf
  have hi : (g' 49).toNat < ks.length := by have := f4; rw [hf] at this; exact this rfl
  have hm : ks[(g' 49).toNat].2.1 = m := by
    have := f3 (by rw [hf]; exact hi)
    simp only [hf, ite_true] at this
    exact this
  refine ⟨kb, m, σ, fk f g k, hG, hW, hTe.symm, hA.1, h30, hsh, hi, hm, ?_⟩
  show (plug ctx (Node.mk a (ks.set (g' 49).toNat (ks[(g' 49).toNat].1, m, ks[(g' 49).toNat].2.2 + 1 * c))
    es)).entries = _
  rw [found_entries hA hT (edges_shape hn) hi hm, hTe, fk_succ f g hG.2.2.1]

end

sym_walk wFf := run code jt cuts ff.i ff.S
sym_walk wFd := run code jt cuts fd.i fd.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- `PV` across a leaf whose writes are on the frame, the ghosts kept. -/
theorem pv_leaf (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) A P g' st (rtRel σ0.own)) (hc : Std0 A = true)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g' st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hl : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 376)) = true)
    (hP : PV rt σ0 m0 f g tf tg g' st.data) : PV rt σ0 m0 f g tf tg g' st'.data := by
  obtain ⟨t, h, k, c, T, ctx, nd, kb, m, σ, fc, hG, hW, hrest⟩ := hP
  exact ⟨t, h, k, c, T, ctx, nd, kb, m, σ, fc, hG, world_leaf hpre hS hA hc hm hw hl hW, hrest⟩

/-- **After the clone's `free`**: on to the value's update `v`. -/
theorem ff_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ff (PV rt σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) v (PV rt σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ .v g'' < μ .ff g') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wFf ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨_, next_as hA hm hpc (B := v) (σ := []) (p := 6) (lim := [])
    (by decide +kernel) (by decide +kernel) (fresh2_none (Nat.le_of_eq rfl)) (fun q hq => by cases hq)
    (fun q hq => by cases hq) (pv_leaf hpre hS hA (by decide +kernel) hm (lim := []) (by decide +kernel) rfl hA.p),
    mu_rank rfl (by simp [Pos.Ok]) (by decide)⟩, trivial⟩

/-- The frame's RSP at a leaf that leaves it at `RSP + 0` of the frame region. -/
theorem rsp_leaf {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) A P g' st (rtRel σ0.own)) (hc : Std0 A = true)
    {Sy : SState} {d : MachineData} (hm : Match (A.envAt k g' st.data) Sy d)
    (h : Sy.reg .rsp = some (.ptr 0 0)) : rspOf d = rspOf m0 - BitVec.ofNat 64 368 := by
  rw [show rspOf d = _ from hm.regs .rsp _ h]
  show (A.envAt k g' st.data).base 0 + BitVec.ofInt 64 0 = _
  rw [Env.base_eq (region_get (k := k) (g' := g') (d := st.data) hc (i := 0) (by decide))]
  show g' 17 + BitVec.ofInt 64 0 = _
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact base17 hA

/-- **Found**: an empty key (no clone) on to `v`, or the clone's `free` (then `ff`). -/
theorem fd_step (hp : Placed code k) {Sr : Nat} (hfree : FreeSpec rt Sr) (hSr : Sr + 368 ≤ S)
    (hpre : AddScaledPre rt S σ0 f g tf tg m0)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) fd (PFd rt σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) v (PV rt σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ .v g'' < μ .fd g') ∨
      ∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ff (PV rt σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ .ff g'' < μ .fd g') st := by
  have hS : 368 ≤ S := by omega
  have hC := ctx hpre hS
  have hc : Std0 fd = true := by decide +kernel
  obtain ⟨t, h, kk, kb, m, c, T, H, ctx, nd, hl, ⟨σ, xs, hG, hW, hCl, hSp, -, hAr, -, hPS, hn, h30⟩, hf⟩ := hA.p
  have h29 : (g' 29).toNat = m.length := hCl.1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wFd ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st1 ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- an empty key: no clone
    have hz : g' 29 = 0 := (zero_test (.var 29) hcd.1).mp rfl
    have hm0 : m.length = 0 := by rw [← h29, hz]; rfl
    have hxs : xs = [] := by rw [hCl.2.2.1]; simp [Buf.block, hm0]
    subst hxs
    have hW' := world_leaf hpre hS hA hc hm (lim := []) (by decide +kernel) rfl hW
    exact .done _ (.inl ⟨_, next_as hA hm hpc (B := v) (σ := []) (p := 6) (lim := []) (by decide +kernel)
      (by decide +kernel) (fresh2_none (Nat.le_of_eq rfl)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      ⟨t, h, kk, c, T, ctx, nd, hitAt_of hG hW' hAr hPS hn h30 hf⟩, mu_rank rfl (by simp [Pos.Ok]) (by decide)⟩)
  · -- the clone's `free`
    have hz : g' 29 ≠ 0 := fun h0 => by have := (zero_test (.var 29) hcd.1).mpr h0; cases this
    have hm0 : m.length ≠ 0 := fun h0 => hz (by apply BitVec.eq_of_toNat_eq; rw [h29, h0]; rfl)
    have hxs : xs = [(g' 28, 8 * m.length)] := by rw [hCl.2.2.1]; simp [Buf.block, hm0]
    subst hxs
    set x : BitVec 64 × Nat := (g' 28, 8 * m.length) with hxdef
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk01 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
    have hW1 := world_leaf hpre hS hA hc hm (lim := [(0, 0, 8)]) (by decide +kernel) rfl hW
    have hSp1 : Spare σ0 m0 σ [x] st1.data := fun b hb => (hSp b hb).kept hk1
    have hrsp := rsp_leaf hA hc hm (by decide +kernel)
    have hrdi : reg st1.data .rdi = g' 28 := hm.regs .rdi (.var 28) (by decide +kernel)
    have hxl : x ∈ σ.live := by
      obtain ⟨r, hr⟩ := swapLive_spare hW1.2.2.2.2.1
      exact hr.mem_iff.mpr (List.mem_cons_self ..)
    have hx0 : x.1 ≠ 0 := (hW1.1.1.2.1.2.2 x hxl).2.2.1
    have hPc : FreePre rt Sr σ (8 * m.length) st1.data ∧ st1.data.df = false :=
      ⟨freePre_live (callee_rtPre_rt hC hSr hrsp hk01 hW1.1)
        (by show (reg st1.data .rdi, 8 * m.length) ∈ _; rw [hrdi]; exact hxl) (fun i hi h => by
          rw [show st1.data.regs.get64 .rdi = g' 28 from hrdi] at h
          obtain ⟨hm', hn'⟩ := stack_ok hC (callee_stack hC hSr hrsp h).1
          rcases ((hSp1 x (List.mem_singleton_self x)).2.2 i hi).1 with h | h
          · exact hn' h
          · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm'; cases hm'), hW1.2.1⟩
    have hGx := fun a (ha : InRange x.1 x.2 a) => spare_byte hpre hS hW1 hSp1 (List.mem_singleton_self x) ha
    refine Eventually.mono (At2.call hA hm hpc (hfree σ (8 * m.length)) hPc rfl (B := ff) (σ := [])
      (res := []) (resM := []) (p := 6) (lim := [(0, 0, 8)]) (clim := []) (cp := [])
      (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ InRange x.1 x.2 a ∨ (st1.data.dmem.get? a).isNone)
      (by decide +kernel) ?_) fun st2 h => .inr ⟨_, h, mu_rank rfl (by simp [Pos.Ok]) (by decide)⟩
    intro st2 ⟨⟨σ', hcase⟩, hdf2⟩
    rw [hrdi] at hcase
    obtain ⟨-, hpost, hlive⟩ := hcase.1.resolve_left fun h0 => hx0 h0.1
    have hW2 : World rt σ0 m0 tf σ' (fk f g kk) (some T) [] st2.data :=
      world_post hpre hSr hk01 hW1 hrsp hpost hcase.2 hdf2 hGx
        ⟨σ.live.erase x, List.perm_cons_erase hxl, by rw [hlive]; rfl⟩ (fun b hb => by cases hb)
        (by have := hW1.2.2.2.2.2.2.1; rw [List.pairwise_append] at this; rw [List.append_nil]; exact this.1)
    refine ⟨CallEff.of_rt_free hpost hk01 hW1.1.2 (fun _ h => .inl (.inl h))
        (fun a h => .inl (callee_out hC hSr hrsp h).1)
        (fun a h => (hGx a h).1)
        (fun r b sz hr j hj => hk1 _ (hA.wf.mapped r b sz hr j hj))
        (call_apart0 hpre hS hA hc hSr hW1.1 hrsp (fun a h => (hGx a h).1) fun r h6 b sz hr => by
          have := regions_lt (B := fd.toCut) (g' := g') hr
          have : fd.rs.length = 6 := rfl
          omega),
      (fun c hc => by cases hc), fresh2_none (Nat.le_of_eq rfl), (fun q hq => by cases hq),
      (fun q hq => by cases hq),
      fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) (by decide +kernel) h))
        (fun h => .inr (.inl h)),
      ⟨t, h, kk, c, T, ctx, nd, hitAt_of hG hW2 hAr hPS hn h30 hf⟩⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
