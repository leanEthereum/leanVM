module

public import ProverX64V3Clmul.Shim.Tail
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Shim.Cuts
public meta import ProverX64V3Clmul.Shim.Contracts

/-!
# `leanvm_prover_prove`: a call of `free`

`free_call`: a leaf at a call of `free` (through its GOT slot or R13) on a block `b` of the ones to
give back reaches the cut `B` after it, the ghosts unchanged, the runtime giving back the rest, the
direction flag clear and the buffer's bytes kept. The cut's born regions (from 6) lie in other
blocks to give back.
-/

namespace ProverX64V3Clmul.Shim

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement

@[expose] public section

section
variable [Host] {c : Ctx} {x : Input} {R : BitVec 64 → Prop}

/-- **A call of `free`** of a block `b` to give back, from a leaf of `A` to the cut `B` after it:
the ghosts under `sg` (`gC sg [] []`, `gOf sg`), `P'` from the runtime giving back the rest, the
direction flag and the buffer's bytes. -/
theorem free_call (he : EntryHyp c x R) (hfree : FreeSpec c.rt c.S) {A B : Cut2}
    (hrs : A.rs.take 6 = baseRs) (hlab : A.labels = labsIdx)
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH A P g s (rtRel c.σ₀.own)) {todo : List HeapBlock} {dh : DataMem}
    (hrt : Rt c todo dh s.data.dmem) (hdf : s.data.df = false) {S : SState} {s1 : MachineState}
    (hm : Match (A.envAt c.k g s.data) S s1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt c.k g s.data) c.k s1 (.call "free" i)) (hi : B.i = i)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hlim : limOk A lim = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) {b : HeapBlock} (hb : b ∈ todo)
    (hrdi : reg s1.data .rdi = b.1) {sg : List (Nat × Sym)}
    (hok : callOk2 sg [] [] A B A.rs.length S lim [] [] = true)
    (hcv : (A.dirty ++ lim ++ []).all (covered sg (exOf [] []) A B) = true)
    (hreg6 : ∀ r bb n, 6 ≤ r → (A.envAt c.k g s.data).regions[r]? = some (bb, n) → ∀ j < n,
      ∃ b' ∈ todo, b' ≠ b ∧ InRange b'.1 b'.2 (bb + BitVec.ofNat 64 j))
    (hBlen : B.rs.length ≤ A.rs.length)
    (hal : ∀ d, ∀ q ∈ B.aliases, q.1.eval (B.envAt c.k (gOf sg (A.envAt c.k g s.data)) d) =
      (B.envAt c.k (gOf sg (A.envAt c.k g s.data)) d).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ d, ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt c.k (gOf sg (A.envAt c.k g s.data)) d)).toNat < q.2)
    (hP : ∀ s2 : MachineState, Rt c (todo.erase b) dh s2.data.dmem → s2.data.df = false →
      (∀ bs, bs.length ≤ c.cap → BytesAt s.data.dmem c.buf bs → BytesAt s2.data.dmem c.buf bs) →
      P' (gOf sg (A.envAt c.k g s.data)) s2.data) :
    Eventually (step1 Host.exe)
      (fun s2 ↦ At2 c.k c.m0 frameSize c.Out NoH B P' (gOf sg (A.envAt c.k g s.data)) s2 (rtRel c.σ₀.own)) s1 := by
  obtain ⟨hrt1, hk1, hsame⟩ := leaf_rt he hrs hA hm hw hlim hrt
  obtain ⟨σ, hn1, ht1⟩ := hrt1
  have hA0 : A.rs[0]? = some (17, frameSize + 8) := by
    rw [← List.getElem?_take_of_lt (show 0 < 6 by decide), hrs]; rfl
  have hrsp1 : rspOf s1.data = c.base := by
    rw [show c.base = c.base + BitVec.ofNat 64 0 by simp]
    exact leaf_ptr0 hA0 hA.fixed hm hrsp
  have hdf1 : s1.data.df = false := hm.df.trans hdf
  obtain ⟨hlb, hfb, -⟩ := ht1.2 b hb
  obtain ⟨hmb, hnwb, -⟩ := hn1.2.1.2.2 b hlb
  have hpre : FreePre c.rt c.S σ b.2 s1.data := by
    refine ⟨rtpre_of he hn1 hk1 hrsp1, .inr ?_⟩
    rw [hrdi]
    exact ⟨hlb, hmb, hnwb, fun i hi hs ↦ stackRet_not_fresh he hrsp1 hs (hfb i hi)⟩
  have hfreshG : ∀ a, InRange b.1 b.2 a → c.Fresh a := fun a hin ↦ by
    obtain ⟨j, hj, rfl⟩ := inRange_exists hnwb hin
    exact hfb j hj
  have hgC : ∀ d, gC sg [] [] (A.envAt c.k g s.data) d = gOf sg (A.envAt c.k g s.data) :=
    fun _ ↦ rfl
  have hspec := hfree σ b.2
  refine Eventually.mono (At2.call hA hm hpc hspec ⟨hpre, hdf1⟩ hi (σ := sg) (res := [])
    (resM := []) (p := A.rs.length) (lim := lim) (clim := []) (cp := [])
    (Rc := Rc c σ (InRange b.1 b.2) s1.data) hok ?_) fun s2 h ↦ h
  intro s2 ⟨hpost, hdf2⟩
  have hpost' := hpost
  obtain ⟨σ', h0 | ⟨-, hrp, -⟩⟩ := hpost
  · exact absurd (hrdi ▸ h0.1) (hn1.2.1.2.2 b hlb).2.2.1
  rw [hrdi] at hrp
  refine ⟨callEff_rt_give he hrs hlab hA hrp hn1.2.2.2 hk1 hrsp1 (fun a h ↦ .inr h) hfreshG (fun _ h ↦ h) ?_,
    fun _ hc ↦ (List.not_mem_nil hc).elim, fresh2_none hBlen, ?_, ?_,
    fun a h ↦ .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) hcv (h.elim id False.elim)),
    ?_⟩
  · intro r bb n h6 hr j hj hrc
    obtain ⟨b', hb', hne, hin⟩ := hreg6 r bb n h6 hr j hj
    obtain ⟨hl', hf', -⟩ := ht1.2 b' hb'
    obtain ⟨hm', hnw', -⟩ := hn1.2.1.2.2 b' hl'
    obtain ⟨t, ht, he'⟩ := inRange_exists hnw' hin
    rw [he'] at hrc
    rcases hrc with h | h | h | h
    · exact hn1.2.1.1 b' hl' t ht h
    · exact below_not_fresh he h (hf' t ht)
    · obtain ⟨u, hu, he''⟩ := inRange_exists hnwb h
      exact live_apart hn1.2.1 hl' hlb hne ht hu he''
    · have := hm' t ht
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  · rw [hgC s2.data]
    exact hal s2.data
  · rw [hgC s2.data]
    exact hbd s2.data
  · rw [hgC s2.data]
    refine hP s2 (rt_free hn1 ht1 hk1 (fun a h ↦ ?_) hb hrdi hpost') hdf2 fun bs hlen hbs ↦ ?_
    · unfold scratch at h
      rw [hrsp1] at h
      exact below_not_fresh he h
    · refine buf_post he hrp hn1.2.2.2 hk1 hrsp1 (fun j hj hG ↦ ?_) hlen
        (buf_leaf he hrs hA.fixed hlim hsame hlen hbs)
      exact (steady_buf' he hj).calm.1 (hfreshG _ hG)

/-- The ghosts of an edge under no substitution: the source's. -/
theorem gOf_nil {A : Cut2} {k : Nat} {g : Nat → BitVec 64} {d : MachineData} :
    gOf [] (A.envAt k g d) = g := rfl

omit [Host] in
/-- A test of a ghost against `0`. -/
theorem eval_eq0 [Kraken.Labels] (env : Env) (j : Nat) :
    (SBool.cmp .eq .W64 (.var j) (.lit 0)).eval env = (env.vars j == 0#64) := by
  show (low .W64 (env.vars j) == low .W64 (BitVec.ofNat 64 0)) = _
  simp [low]

/-- **An edge to `B`**: a leaf of `A` at `B`, under `σ`, its new regions (from `p`) given, `P'`
from the runtime, the direction flag and the buffer's bytes. -/
theorem next_edge (he : EntryHyp c x R) {A B : Cut2} (hrs : A.rs.take 6 = baseRs)
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH A P g s (rtRel c.σ₀.own)) {todo : List HeapBlock} {dh : DataMem}
    (hrt : Rt c todo dh s.data.dmem) (hdf : s.data.df = false) {S : SState} {s1 : MachineState}
    (hm : Match (A.envAt c.k g s.data) S s1.data) (hpc : s1.pc = Host.addrOf (c.k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p S lim = true) (hlim : limOk A lim = true)
    (hcv : (A.dirty ++ lim).all (covered σ [] A B) = true)
    (hfr : Fresh2 c.m0 s1.data c.Out B (gOf σ (A.envAt c.k g s.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt c.k (gOf σ (A.envAt c.k g s.data)) s1.data) =
      (B.envAt c.k (gOf σ (A.envAt c.k g s.data)) s1.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt c.k (gOf σ (A.envAt c.k g s.data)) s1.data)).toNat < q.2)
    (hP : Rt c todo dh s1.data.dmem → s1.data.df = false →
      (∀ bs, bs.length ≤ c.cap → BytesAt s.data.dmem c.buf bs → BytesAt s1.data.dmem c.buf bs) →
      P' (gOf σ (A.envAt c.k g s.data)) s1.data) :
    At2 c.k c.m0 frameSize c.Out NoH B P' (gOf σ (A.envAt c.k g s.data)) s1 (rtRel c.σ₀.own) := by
  have hw : writesWithin S lim = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  obtain ⟨hrt1, -, hsame⟩ := leaf_rt he hrs hA hm hw hlim hrt
  refine At2.next hA hm hpc hok hfr hal hbd (fun a h ↦ ?_) (hP hrt1 (hm.df.trans hdf)
    fun bs hlen hbs ↦ buf_leaf he hrs hA.fixed hlim hsame hlen hbs)
  exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) hcv (h.elim id False.elim))

end

end

end ProverX64V3Clmul.Shim
