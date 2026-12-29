module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftMain.Sort
public import ProverAsm.Heavy

/-!
# `driftsort_main`'s contract

`rd_step`: after `drift::sort`, the scratch's block (above 512 words) `free`d, to `x`. `x_step`: the
return, with `SortPost`: the slice holds `keySort sizes xs`, the live blocks the entry's.

`driftsort_spec`: the ingested code placed on the host meets `DriftsortSpec` with `S` bytes of
stack, given the contracts of `malloc` and `free` and of `drift::sort` in lazy mode (`DriftSortS`), each with
`S - 4160` bytes (its frame and a callee's return slot below the return address).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftMain

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverAsm.Bus.X64.Coarsen (ult64 eq64)
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Vec

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

sym_walk wRd := run code (jumpTable code) cuts rd.i rd.S
sym_walk wX := run code (jumpTable code) cuts x.i x.S

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {sizes xs : List Nat}
  {sp c : BitVec 64} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **After `drift::sort`**: the block `free`d when there is one, to `x`. -/
theorem rd_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 4160 ≤ S)
    (hpre : Pre rt S σ0 sizes xs sp c m0)
    (hA : At2 k m0 4160 (Out σ0 S m0) Hp rd (PRd rt σ0 m0 sizes xs) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', At2 k m0 4160 (Out σ0 S m0) Hp x (PX rt σ0 m0 sizes xs) g' st' (rtRel σ0.own)) st := by
  have hS : 4160 ≤ S := by omega
  obtain ⟨hdf, h20, hv, σ, hrt, hscr⟩ := hA.p
  have hlen : (keySort sizes xs).length = xs.length := (keySort_perm sizes xs).length_eq
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRd ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no block
    have hc1 : (g 20).toNat ≤ 512 := by
      have h := hc.1
      have e : (rd.envAt k g st.data).vars 20 = g 20 := rfl
      simp only [SBool.eval, Sym.eval, ult64, eq64, Bool.or_eq_true, decide_eq_true_eq,
        beq_iff_eq, e] at h
      rcases h with h | h
      · simp at h; omega
      · simp [h]
    obtain ⟨-, -, -, hl⟩ | ⟨h512, -⟩ := hscr
    · refine .done _ ⟨_, hA.next (B := x) hm hpc (σ := []) (p := 3) (lim := [(0, 0, 4160)])
        (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
        (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
          .inr) ⟨(Coarsen.df_leaf hm).trans hdf,
          v_leaf hpre hS hA rfl hm (lim := [(0, 0, 4160)]) (by decide +kernel) (by decide) hlen hv, σ,
          rtAt_leaf hpre hS hA rfl hm (lim := [(0, 0, 4160)]) (by decide +kernel) (by decide) hrt, hl⟩⟩
    · omega
  · -- `free` of the block
    have hc1 : 512 < (g 20).toNat := by
      have h := hc.1
      have e : (rd.envAt k g st.data).vars 20 = g 20 := rfl
      simp only [SBool.eval, Sym.eval, ult64, eq64, Bool.or_eq_false_iff, decide_eq_false_iff_not,
        beq_eq_false_iff_ne, ne_eq, e] at h
      obtain ⟨h1, h2⟩ := h
      simp at h1
      have : (g 20).toNat ≠ 512 := fun x => h2 (BitVec.eq_of_toNat_eq (by simp [x]))
      omega
    obtain ⟨h512, -⟩ | ⟨-, -, h0, hl, hnb⟩ := hscr
    · omega
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 4160 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show (rd.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (env := rd.envAt k g st.data) (b := g 17) (n := 4168) rfl, base17 hA]
      exact BitVec.add_zero _
    have hrdi : reg st1.data .rdi = g 23 := hm.regs .rdi (.var 23) rfl
    have hrt1 : RtAt rt σ0 m0 σ st1.data :=
      rtAt_leaf hpre hS hA rfl hm (lim := [(0, 0, 4160)]) (by decide +kernel) (by decide) hrt
    have hv1 := v_leaf hpre hS hA rfl hm (lim := [(0, 0, 4160)]) (by decide +kernel) (by decide) hlen hv
    have hnb1 := hnb.kept hk1
    have hblk : ∀ a, InRange (reg st1.data .rdi) (8 * rN xs.length) a → σ0.own a ∨ Unm m0 a :=
      fun a h => by
        obtain ⟨i, hi, rfl⟩ := StackOffsets.inRange_elim h
        rw [hrdi]; exact (hnb1.2.2 i hi).1
    have hoff : ∀ i < 8 * rN xs.length, ¬scratchRet st1.data Sr (g 23 + BitVec.ofNat 64 i) := fun i hi hs => by
      obtain ⟨hs', -⟩ := callee_stack hpre hSr hrsp hs
      obtain ⟨hm', ho⟩ := stack_ok hpre hs'
      rcases (hnb1.2.2 i hi).1 with h | h
      · exact ho h
      · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm'; cases hm'
    refine Eventually.mono (At2.call hA hm hpc (hfree σ (8 * rN xs.length))
      ⟨⟨callee_rtPre hpre hSr hrsp hk0 hrt1, .inr ⟨by rw [hrdi, hl]; simp, by rw [hrdi]; exact hnb1.1,
        by rw [hrdi]; exact hnb1.2.1, by rw [hrdi]; exact hoff⟩⟩, (Coarsen.df_leaf hm).trans hdf⟩ rfl
      (σ := []) (res := []) (resM := []) (p := 3) (lim := [(0, 0, 4160)]) (clim := []) (cp := [])
      (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ InRange (reg st1.data .rdi) (8 * rN xs.length) a ∨
        (st1.data.dmem.get? a).isNone)
      (by decide +kernel) ?_) fun st2 h => ⟨_, h⟩
    intro st2 ⟨⟨σ2, hcase⟩, hdf2⟩
    have hrdi0 : reg st1.data .rdi ≠ 0 := by rw [hrdi]; exact h0
    obtain ⟨-, hpost, hl2⟩ := hcase.1.resolve_left fun h => hrdi0 h.1
    refine ⟨CallEff.of_rt_free hpost hk0 (fun a h => hrt1.2.2 a h) (fun a h => .inl (.inl h))
        (fun a h => .inl (callee_scratch hpre hSr hrsp h).1) hblk
        (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi))
        (call_apart hpre hS hSr hA rfl rfl hrt1 hrsp (fun a h => (hblk a h).elim .inl fun h => .inr (.inl h))),
      (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
      (fun q hq => by cases hq),
      fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _)
        (by decide +kernel) h)) (fun h => (h : False).elim),
      hdf2,
      v_call hpre hSr hpost hrt1 hrsp hk0 (fun a hV hb => ?_) hlen hv1, σ2,
      rtAt_post hpost hrt1 hk0 hblk, by rw [hl2, hrdi, hl, List.erase_cons_head]⟩
    obtain ⟨hmv, hov, -⟩ := v_ok hpre hV
    rcases hblk a hb with h | h
    · exact hov h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hmv; cases hmv

/-- Where a run of `driftsort_main` ends: its return with `SortPost`, or `Stp`. -/
def Done (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) (σ0 : RtState) (sizes xs : List Nat) (m0 : MachineData)
    (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ SortPost rt S σ0 sizes xs m0 st.data) ∨
    Stp st

/-- **The return**: `SortPost`. -/
theorem x_step (hp : Placed code k) (hS : 4160 ≤ S) (hpre : Pre rt S σ0 sizes xs sp c m0)
    (hA : At2 k m0 4160 (Out σ0 S m0) Hp x (PX rt σ0 m0 sizes xs) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done Stp rt S σ0 sizes xs m0) st := by
  obtain ⟨hdf, hv, σ, hrt, hl⟩ := hA.p
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hn := pre_n hpre
  have hlen : (keySort sizes xs).length = xs.length := (keySort_perm sizes xs).length_eq
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wX ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ (.inl ?_), trivial⟩
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := []) (by decide +kernel)
  have hrt' : RtAt rt σ0 m0 σ st'.data :=
    rtAt_leaf hpre hS hA rfl hm (lim := []) (by decide +kernel) (by decide) hrt
  have hv' := v_leaf hpre hS hA rfl hm (lim := []) (by decide +kernel) (by decide) hlen hv
  have hV : ∀ a, InV m0 a ↔ InRange (reg m0 .rdi) (8 * xs.length) a := fun a => by
    unfold InV; rw [hn]
  refine ⟨e1, e2, σ, keySort sizes xs, ⟨rtPost_saved e3 fun _ h => h, hrt'.1, hrt'.2.1.1, e4.mono fun a h => ?_,
    fun a h => (hrt'.2.2 a h).imp_right .inl, hrt'.got, hrt'.threads⟩,
    fun a h => v_not_own hpre hrt' ((hV a).mpr h), by rw [hl],
    hv', keySort_perm sizes xs, keySort_sorted sizes xs,
    (Coarsen.df_leaf hm).trans hdf⟩
  rcases h with h | h | h | h
  · rw [List.append_nil] at h
    obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
    have hq' : q = (0, 0, 4160) := List.mem_singleton.mp hq
    subst hq'
    have hb' : (b, sz) = (g 17, 4168) := Option.some.inj (hb.symm.trans rfl)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb'
    rw [base17 hA, toNat_sub_ofNat (by omega)] at h1 h2
    refine .inr (.inl ?_)
    unfold scratch
    rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
    simp only at h1 h2
    omega
  · exact (h : False).elim
  · rcases out_cases hpre h with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ((hV a).mp h)))
  · exact .inr (.inr (.inr h))

/-- **A run of `driftsort_main`** ends at its return or at `Stp`, with the contracts of `malloc` and `free` for `Sm`
bytes of stack and of `drift::sort` in lazy mode for `Sd`, each at most `S - 4160`. For
a slice of less than `2^63` bytes the only stop of its own is that of a failed `malloc`. -/
theorem driftsort_run (hst : ∀ st, AllocStop st → Stp st)
    (hp : Placed code k) {Sm Sd : Nat} (hmal : MallocSpec rt Sm)
    (hfree : FreeSpec rt Sm) (hSm : Sm + 4160 ≤ S) (hdrift : DriftSortS Stp rt Sd false)
    (hSd : Sd + 4160 ≤ S)
    {σ0 : RtState} {sizes xs : List Nat} {sp c : BitVec 64} {m0 : MachineData} (hpre : Pre rt S σ0 sizes xs sp c m0)
    (hcap : 8 * xs.length < 2 ^ 63 ∨ ∀ st, AtStop st → Stp st) :
    Eventually (step1 Host.exe) (Done Stp rt S σ0 sizes xs m0) ⟨m0, Host.addrOf k⟩ := by
  have hS : 4160 ≤ S := by omega
  have fromDs : ∀ {g st}, At2 k m0 4160 (Out σ0 S m0) Hp ds (PDs rt σ0 m0 xs) g st (rtRel σ0.own) →
      Eventually (step1 Host.exe) (Done Stp rt S σ0 sizes xs m0) st := fun hA =>
    Eventually.bind (ds_step hp hdrift hSd hpre hA) fun _ h => h.elim
      (fun ⟨_, hA⟩ => Eventually.bind (rd_step hp hfree hSm hpre hA) fun _ ⟨_, hA⟩ =>
        x_step hp hS hpre hA)
      fun h => .done _ (.inr h)
  refine Eventually.bind (entry_step hcap hp hS hpre) fun _ h => ?_
  rcases h with ⟨_, hA⟩ | ⟨_, hA⟩ | h
  · exact fromDs hA
  · refine Eventually.bind (ma_step hp hmal hSm hpre hA) fun _ ⟨_, hA⟩ => ?_
    exact Eventually.bind (pm_step hst hp hS hpre hA) fun _ h => h.elim (fun ⟨_, hA⟩ => fromDs hA)
      fun h => .done _ (.inr h)
  · exact .done _ (.inr h)

omit [Host] in
theorem entry_label [Host] (hp : Placed code k) : Kraken.label! driftsortLabel = Host.addrOf k :=
  hp.label (j := 0) rfl

/-- **`driftsort_main` meets `DriftsortS`**: a slice of less than `2^63` bytes, a run that ends at its return,
at a failed `malloc` or where `drift::sort` stops. -/
theorem driftsort_to (hst : ∀ st, AllocStop st → Stp st) (hp : Placed code k) {Sm Sd : Nat}
    (hmal : MallocSpec rt Sm) (hfree : FreeSpec rt Sm) (hSm : Sm + 4160 ≤ S)
    (hdrift : DriftSortS Stp rt Sd false) (hSd : Sd + 4160 ≤ S) : DriftsortS Stp rt S := by
  intro σ0 sizes xs sp c m0 ⟨hpre, h63⟩
  rw [entry_label hp]
  exact driftsort_run hst hp hmal hfree hSm hdrift hSd (hpre := hpre) (.inl h63)

/-- **`driftsort_main` meets its contract**, with the contracts of `malloc` and `free` for `Sm`
bytes of stack and of `drift::sort` in lazy mode for `Sd`, each at most `S - 4160`. -/
theorem driftsort_spec (hp : Placed code k) {Sm Sd : Nat} (hmal : MallocSpec rt Sm)
    (hfree : FreeSpec rt Sm) (hSm : Sm + 4160 ≤ S) (hdrift : DriftSortSpec rt Sd false)
    (hSd : Sd + 4160 ≤ S) : DriftsortSpec rt S := by
  intro σ0 sizes xs sp c m0 hpre
  rw [entry_label hp]
  exact driftsort_run (Stp := AtStop) (fun _ h => h.atStop) hp hmal hfree hSm hdrift.toS hSd (hpre := hpre)
    (.inr fun _ h => h)

end

end

#guard_axioms driftsort_to
#guard_axioms driftsort_spec

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftMain
