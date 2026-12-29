module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftMain.Malloc
import Elf.X64.Sym.Cfg.RtPost

/-!
# `driftsort_main`: the call of `drift::sort`

`ds_step`: `drift::sort` by its contract in lazy mode (`DriftSortS … false`, which covers both
modes: the eager flag only narrows the calls it makes). Its regions: the slice (`InV`), the scratch
(the frame's 512 words above the callee's return slot, `FrHi`, or the block, `InBuf`), and `sizes`,
the closure and the captured `sizes`' pointer and length, the function's own (`Mine`), apart as the
precondition has them. It writes the slice and the scratch: the frame's scratch is the callee's
range `(0, 16, 4112)` of the frame's region.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftMain

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Vec

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

sym_walk wDs := run code (jumpTable code) cuts ds.i ds.S

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {sizes xs : List Nat}
  {sp c : BitVec 64} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- The precondition's regions, pairwise apart. -/
theorem pre_aparts (hpre : Pre rt S σ0 sizes xs sp c m0) :
    Apart c 16 (reg m0 .rdi) (8 * xs.length) ∧ Apart c 16 sp (8 * sizes.length) ∧
      Apart c 16 (reg m0 .rdx) 8 ∧ Apart (reg m0 .rdi) (8 * xs.length) sp (8 * sizes.length) ∧
      Apart (reg m0 .rdi) (8 * xs.length) (reg m0 .rdx) 8 ∧ Apart sp (8 * sizes.length) (reg m0 .rdx) 8 := by
  obtain ⟨-, hpw⟩ := pre_regions hpre
  obtain ⟨h1, hpw⟩ := List.pairwise_cons.mp hpw
  obtain ⟨h2, hpw⟩ := List.pairwise_cons.mp hpw
  obtain ⟨h3, -⟩ := List.pairwise_cons.mp hpw
  exact ⟨h1 (reg m0 .rdi, 8 * xs.length) (by simp), h1 (sp, 8 * sizes.length) (by simp),
    h1 (reg m0 .rdx, 8) (by simp), h2 (sp, 8 * sizes.length) (by simp), h2 (reg m0 .rdx, 8) (by simp),
    h3 (reg m0 .rdx, 8) (by simp)⟩

/-- **The closure**, where the function's own bytes are as at the entry. -/
theorem clos_at (hpre : Pre rt S σ0 sizes xs sp c m0) {d : DataMem}
    (hk : ∀ a, Mine σ0 S m0 a → d.get? a = m0.dmem.get? a) : ClosAt d (reg m0 .rdx) c sp sizes := by
  obtain ⟨he, hcs, hcl, hsz⟩ := clos_pre hpre
  obtain ⟨m1, m2, m3⟩ := clos_mine hpre
  refine ⟨ProverAsm.Bus.X64.UsizeAt.of_eq he fun i hi => hk _ (m1 i hi),
    ProverAsm.Bus.X64.UsizeAt.of_eq hcs fun i hi => hk _ (m2 i (by omega)),
    ProverAsm.Bus.X64.UsizeAt.of_eq hcl fun i hi => ?_,
    StackOffsets.UsizesAt.of_eq hsz fun i hi => hk _ (m3 i hi)⟩
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hk _ (m2 (8 + i) (by omega))

/-- `sizes` is not empty: the slice's words index it. -/
theorem sizes_pos (hpre : Pre rt S σ0 sizes xs sp c m0) : 0 < sizes.length := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos hpre.2.2.2.1
  have := hpre.1.2.2.2.1 x hx
  omega

/-- **The call of `drift::sort`**: the slice sorted, at `rd`; or the sort stops. -/
theorem ds_step (hp : Placed code k) (hdrift : DriftSortS Stp rt Sr false) (hSr : Sr + 4160 ≤ S)
    (hpre : Pre rt S σ0 sizes xs sp c m0)
    (hA : At2 k m0 4160 (Out σ0 S m0) Hp ds (PDs rt σ0 m0 xs) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 4160 (Out σ0 S m0) Hp rd (PRd rt σ0 m0 sizes xs) g' st' (rtRel σ0.own)) ∨ Stp st') st := by
  have hS : 4160 ≤ S := by omega
  obtain ⟨hdf, h20, hv, σ, hrt, hscr⟩ := hA.p
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hF := toNat_sub_ofNat (x := rspOf m0) (n := 4160) (by omega)
  have hn := pre_n hpre
  have hend := hpre.2.2.2.2
  have hnpos := hpre.2.2.2.1
  have hspos := sizes_pos hpre
  have h17 := base17 hA
  have hb0 : (ds.envAt k g st.data).regions[0]? = some (g 17, 4168) := rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wDs ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 4160 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (ds.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb0, h17]
    exact BitVec.add_zero _
  have hrt1 : RtAt rt σ0 m0 σ st1.data :=
    rtAt_leaf hpre hS hA rfl hm (lim := [(0, 0, 4160)]) (by decide +kernel) (by decide) hrt
  have hv1 := v_leaf hpre hS hA rfl hm (lim := [(0, 0, 4160)]) (by decide +kernel) (by decide) rfl hv
  have hmk : ∀ a, Mine σ0 S m0 a → st1.data.dmem.get? a = m0.dmem.get? a := fun a ha =>
    mine_leaf hpre hS hA ⟨rfl, by decide, rfl⟩ hm (lim := [(0, 0, 4160)]) (by decide +kernel) (by decide) ha
  have hrdi : reg st1.data .rdi = reg m0 .rdi := (hm.regs .rdi (.var 5) rfl).trans (hA.fixed.regs .rdi)
  have hrsi : reg st1.data .rsi = reg m0 .rsi := (hm.regs .rsi (.var 4) rfl).trans (hA.fixed.regs .rsi)
  have hr9 : reg st1.data .r9 = reg m0 .rdx := (hm.regs .r9 (.var 3) rfl).trans (hA.fixed.regs .rdx)
  have hrdx : reg st1.data .rdx = g 23 := hm.regs .rdx (.var 23) rfl
  have hrcx : reg st1.data .rcx = g 21 := hm.regs .rcx (.var 21) rfl
  obtain ⟨hc1, hc2, hc3, ha1, ha2, ha3⟩ := pre_aparts hpre
  obtain ⟨m1, m2, m3⟩ := clos_mine hpre
  -- the scratch: its bytes of one kind, data memory, not wrapping; its size
  have hscrK : ∃ p, (p = 0 ∨ p = 2) ∧ ∀ i < 8 * (g 21).toNat, Kind σ0 S m0 σ (g 23 + BitVec.ofNat 64 i) p := by
    rcases hscr with ⟨-, e23, e21, -⟩ | ⟨-, e21, -, -, hnb⟩
    · refine ⟨0, .inl rfl, fun i hi => ?_⟩
      show FrHi m0 _
      rw [e21] at hi
      unfold FrHi
      rw [e23, h17, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by rw [hF]; omega), hF]
      omega
    · exact ⟨2, .inr rfl, fun i hi => (hnb.2.2 i (by rw [e21] at hi; exact hi))⟩
  have hscrNW : NoWrap (g 23) (8 * (g 21).toNat) := by
    rcases hscr with ⟨-, e23, e21, -⟩ | ⟨-, e21, -, -, hnb⟩
    · unfold NoWrap; rw [e21, e23, h17, toNat_add_ofNat _ _ (by rw [hF]; omega), hF]; omega
    · rw [e21]; exact hnb.2.1
  have hscrM : Mapped st1.data.dmem (g 23) (8 * (g 21).toNat) := by
    rcases hscr with ⟨-, e23, e21, -⟩ | ⟨-, e21, -, -, hnb⟩
    · intro i hi
      rw [e21] at hi
      refine hk0.getRt (frame_ok hpre hS (a := g 23 + BitVec.ofNat 64 i) ?_ ?_).2.1
        (frame_ok hpre hS (a := g 23 + BitVec.ofNat 64 i) ?_ ?_).1 <;>
        rw [e23, h17, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by rw [hF]; omega), hF] <;>
        omega
    · rw [e21]; exact fun i hi => hk1 _ (hnb.1 i hi)
  have hk : rN xs.length ≤ (g 21).toNat ∧ 48 ≤ (g 21).toNat := by
    rcases hscr with ⟨h, -, e21, -⟩ | ⟨h, e21, -⟩ <;> omega
  have hhalf := rN_half xs.length
  obtain ⟨p, hp02, hscrk⟩ := hscrK
  have hp4 : p < 4 := by omega
  -- the regions
  have hVk : ∀ i < 8 * xs.length, Kind σ0 S m0 σ (reg m0 .rdi + BitVec.ofNat 64 i) 3 := fun i hi => by
    show InV m0 _
    rw [inV_iff hpre, toNat_add_ofNat _ _ (by omega)]; omega
  have hV := v_facts hpre
  have hoff := fun {b : BitVec 64} {n q : Nat} (hq : q < 4) (hn0 : 0 < n) (hnw : NoWrap b n)
    (hkq : ∀ i < n, Kind σ0 S m0 σ (b + BitVec.ofNat 64 i) q) =>
    kind_offStack hpre hS hSr hrt1 hrsp hq hn0 hnw hkq
  have hap := fun {b b2 : BitVec 64} {n n2 q q2 : Nat} (hn0 : 0 < n) (hn2 : 0 < n2) (hqq : q ≠ q2)
    (hq : q < 4) (hq2 : q2 < 4) (h1 : ∀ i < n, Kind σ0 S m0 σ (b + BitVec.ofNat 64 i) q)
    (h2 : ∀ i < n2, Kind σ0 S m0 σ (b2 + BitVec.ofNat 64 i) q2) =>
    StackOffsets.apart_of_disj hn0 hn2 h1 h2 (kind_disj hpre hS hqq hq hq2)
  have hMk : ∀ {b : BitVec 64} {n : Nat}, (∀ i < n, Mine σ0 S m0 (b + BitVec.ofNat 64 i)) →
      ∀ i < n, Kind σ0 S m0 σ (b + BitVec.ofNat 64 i) 1 := fun h => h
  obtain ⟨hall, -⟩ := pre_regions hpre
  have hpreR := fun (x : BitVec 64 × Nat) (hx : x ∈ [(c, 16), (reg m0 .rdi, 8 * xs.length),
    (sp, 8 * sizes.length), (reg m0 .rdx, 8)]) => hall x hx
  have hregs : Regions σ st1.data Sr [(reg m0 .rdi, 8 * xs.length), (g 23, 8 * (g 21).toNat),
      (sp, 8 * sizes.length), (reg m0 .rdx, 8), (c, 16)] := by
    refine ⟨fun x hx => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · have h3 := hoff (q := 3) (by decide) (by omega) hV.1.1 hVk
        exact ⟨h3.1, h3.2, hV.2.2⟩
      · exact ⟨(hoff hp4 (by omega) hscrNW hscrk).1, (hoff hp4 (by omega) hscrNW hscrk).2,
          kind_gotApart hpre hS hp02 hscrk⟩
      · have h := hpreR (sp, 8 * sizes.length) (by simp)
        have h1 := hoff (q := 1) (by decide) (by omega) h.1.1 (hMk m3)
        exact ⟨h1.1, h1.2, h.2.2⟩
      · have h := hpreR (reg m0 .rdx, 8) (by simp)
        have h1 := hoff (q := 1) (by decide) (by omega) h.1.1 (hMk m1)
        exact ⟨h1.1, h1.2, h.2.2⟩
      · have h := hpreR (c, 16) (by simp)
        have h1 := hoff (q := 1) (by decide) (by omega) h.1.1 (hMk m2)
        exact ⟨h1.1, h1.2, h.2.2⟩
    · have hvs : Apart (reg m0 .rdi) (8 * xs.length) (g 23) (8 * (g 21).toNat) :=
        hap (by omega) (by omega) (by omega) (by decide) hp4 hVk hscrk
      have hsM := fun {b : BitVec 64} {n : Nat} (hn0 : 0 < n) (h : ∀ i < n, Mine σ0 S m0 (b + BitVec.ofNat 64 i)) =>
        hap (n := 8 * (g 21).toNat) (by omega) hn0 (by omega : p ≠ 1) hp4 (by decide) hscrk (hMk h)
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
      exact ⟨⟨hvs, ha1, ha2, StackOffsets.apart_symm hc1⟩,
        ⟨hsM (by omega) m3, hsM (by decide) m1, hsM (by decide) m2⟩,
        ⟨ha3, StackOffsets.apart_symm hc2⟩, StackOffsets.apart_symm hc3⟩
  have hPc : DriftSortPreP rt Sr σ false sizes xs c sp st1.data := by
    refine ⟨callee_rtPre hpre hSr hrsp hk0 hrt1, by rw [hrdi]; exact hv1, by rw [hrsi]; exact hn,
      hpre.1.2.2.2.1, hpre.2.2.1, by rw [hrdx, hrcx]; exact hscrM, by rw [hrcx]; omega,
      by rw [hrcx]; exact hk.2, fun h => absurd h (by decide), by rw [hr9]; exact clos_at hpre hmk,
      by rw [hrdi, hrdx, hrcx, hr9]; exact hregs, (Coarsen.df_leaf hm).trans hdf, by rw [hrdi]; exact hend,
      hpre.2.2.2.1⟩
  -- what the call writes: the slice, the scratch
  have hscrG : ∀ a, InRange (reg st1.data .rdx) (8 * (reg st1.data .rcx).toNat) a →
      InLim (ds.envAt k g st.data) [(0, 16, 4112)] a ∨ InBuf σ0 m0 σ a := fun a h => by
    rw [hrdx, hrcx] at h
    obtain ⟨i, hi, rfl⟩ := StackOffsets.inRange_elim h
    rcases hscr with ⟨-, e23, e21, -⟩ | ⟨-, e21, -, -, hnb⟩
    · refine .inl ⟨_, List.mem_singleton_self _, g 17, 4168, hb0, ?_, ?_⟩ <;>
        rw [e21] at hi <;>
        rw [e23, h17, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by rw [hF]; omega), hF] <;>
        simp only <;> omega
    · exact .inr (hnb.2.2 i (by rw [e21] at hi; exact hi))
  have hvG : ∀ a, InRange (reg st1.data .rdi) (8 * xs.length) a → InV m0 a := fun a h => by
    unfold InV; rwa [hrdi, ← hn] at h
  have hmap : ∀ r b n, (ds.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      (st1.data.dmem.get? (b + BitVec.ofNat 64 i)).isSome := fun r b n hr i hi =>
    hk1 _ (hA.wf.mapped r b n hr i hi)
  refine Eventually.mono (At2.callS (Stp := Stp)
    (Qc := DriftSortPost rt Sr σ sizes xs) hA hm hpc (hdrift σ sizes xs c sp) hPc rfl
    (σ := []) (res := []) (resM := []) (p := 3) (lim := [(0, 0, 4160)]) (clim := [(0, 16, 4112)])
    (cp := [])
    (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ (InV m0 a ∨ InBuf σ0 m0 σ a) ∨
      (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 h => h.imp (fun h => ⟨_, h⟩) id
  intro st2 ⟨hpost, hsort, hdf2⟩
  have hGx : ∀ a, (InV m0 a ∨ InBuf σ0 m0 σ a) → (Out σ0 S m0 a ∨ Unm m0 a) := fun a h =>
    h.elim (fun h => .inl (.inr (.inr h))) fun h => h.1.imp_left .inl
  have hApp : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (ds.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬(σ.own (b + BitVec.ofNat 64 i) ∨ scratch st1.data Sr (b + BitVec.ofNat 64 i) ∨
        (InV m0 (b + BitVec.ofNat 64 i) ∨ InBuf σ0 m0 σ (b + BitVec.ofNat 64 i))) :=
    fun r b n hr i hi h => by
    rcases h with h | h | h | h
    · exact call_apart hpre hS hSr hA rfl rfl hrt1 hrsp (G := fun _ => False) (fun _ h => h.elim)
        r b n hr i hi (.inl h)
    · exact call_apart hpre hS hSr hA rfl rfl hrt1 hrsp (G := fun _ => False) (fun _ h => h.elim)
        r b n hr i hi (.inr (.inl h))
    · exact call_apart hpre hS hSr hA rfl rfl hrt1 hrsp (G := InV m0) (fun _ h => .inr (.inr h))
        r b n hr i hi (.inr (.inr h))
    · exact call_apart hpre hS hSr hA rfl rfl hrt1 hrsp (G := InBuf σ0 m0 σ)
        (fun _ h => h.1.elim .inl fun h => .inr (.inl h)) r b n hr i hi (.inr (.inr h))
  refine ⟨CallEff.of_rt_mix hpost hk0 (fun a h => hrt1.2.2 a h) (fun a h => .inl (.inl h))
      (fun a h => .inl (callee_scratch hpre hSr hrsp h).1)
      (fun a h => h.elim (fun h => .inr (.inl (hvG a h))) fun h => (hscrG a h).elim .inl fun h => .inr (.inr h))
      (Gx := fun a => InV m0 a ∨ InBuf σ0 m0 σ a) hGx hmap hApp,
    (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
    (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _)
      (by decide +kernel) h)) (fun h => (h : False).elim),
    hdf2, h20, by rw [← hrdi]; exact hsort, σ,
    ⟨hpost.2.1, ⟨hpost.2.2.1, hrt1.call hpost⟩, hrt1.2.2⟩, ?_⟩
  rcases hscr with ⟨h1, e23, e21, hl⟩ | ⟨h1, e21, h0, hl, hnb⟩
  · exact .inl ⟨h1, e23, e21, hl⟩
  · exact .inr ⟨h1, e21, h0, hl, ⟨fun i hi => hpost.keep.getRt (hnb.2.2 i hi).2 (hk1 _ (hnb.1 i hi)), hnb.2.1,
      hnb.2.2⟩⟩

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftMain
