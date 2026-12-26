module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Seams
public import ProverX64V3Clmul.Runtime.WakeLoopGot

/-!
# `Witness::prove`'s inline dispatches: the kit (x86-64)

`prove` inlines three pool dispatches (`map_collect`'s, `chunks_mut`'s and `fold_reduce`'s, the
seams' segments `702 → 883`, `883 → 1239`, `1239 → 1590`). Their publication, wake loop and join
touch memory that no cut of the function's frame holds (the `Pool`, the workers' array, the
parker words), so a segment leaves the cuts (`At2`) before them and comes back after.

- `At2.enter`: back at a cut `B` over the same regions as a cut `A` the machine was at, from the
  registers and words `B` states, memory kept and changed only in `B`'s dirty ranges, the outer
  memory or where the entry had no data memory.
- The wake loop through `syscall`'s GOT slot (`callq *syscall@GOTPCREL(%rip)`, `955`, `1340` and
  `fold_reduce`'s): `WakeCodeG`, `wake_loopG`, in `Runtime.WakeLoopGot`, which `source::replicate`'s
  dispatch shares.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

/-! ## Back at a cut -/

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st st2 : MachineState}

omit [Host] in
/-- The regions of a cut over another's, with the same ghosts at their bases. -/
public theorem regions_congr (hrs : B.rs = A.rs) (hg : ∀ p ∈ A.rs, g' p.1 = g p.1) :
    B.regions g' = A.regions g := by
  unfold Cut.regions
  rw [show B.toCut.rs = A.toCut.rs from hrs]
  exact List.map_congr_left fun p hp ↦ by rw [hg p hp]

/-- **Back at a cut**: from `At2` at `A` with the machine at `st`, a state `st2` is at `B` over
the same regions (the same base ghosts, read-only and born regions, labels), when memory is kept
and changed from `st` only in `W`, which `B`'s dirty ranges, the outer memory and the bytes the
entry had no data memory at cover (with `A`'s dirty ranges), and `B`'s registers, words, aliases,
vector registers, bounds and facts hold. -/
public theorem At2.enter {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 fsz Out H A P g st rel)
    (hpc : st2.pc = Host.addrOf (k + B.i)) (hrs : B.rs = A.rs) (hro : B.ro = A.ro)
    (hlab : B.labels = A.labels) (hborn : B.born = A.born)
    (hlu : ∀ p ∈ A.labels, A.labels.lookup p.1 = some p.2)
    (hg : ∀ p ∈ A.rs, g' p.1 = g p.1) (hlow : ∀ j < 18, g' j = g j)
    (hk : KeptRel rel m0.dmem st2.data.dmem)
    (hmap : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) → Mapped st2.data.dmem b n) {W : BitVec 64 → Prop}
    (hs : SameOutside st.data.dmem st2.data.dmem W)
    (hcov : ∀ a, InLim (A.envAt k g st.data) A.dirty a ∨ H g a ∨ W a →
      InLim (B.envAt k g' st2.data) B.dirty a ∨ H' g' a ∨ Out a ∨ Unm m0 a)
    (hreg : ∀ p ∈ B.regs, st2.data.regs.get64 p.1 = p.2.eval (B.envAt k g' st2.data))
    (hwd : ∀ w ∈ B.words, ∀ i < w.n,
      st2.data.dmem.get? ((B.envAt k g' st2.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (B.envAt k g' st2.data)) i))
    (hal : ∀ p ∈ B.aliases, p.1.eval (B.envAt k g' st2.data) =
      (B.envAt k g' st2.data).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hvr : ∀ p ∈ B.vregs, VecOk (B.envAt k g' st2.data) p.2 (st2.data.zmms.get512 p.1))
    (hbd : ∀ p ∈ B.bounds, (p.1.eval (B.envAt k g' st2.data)).toNat < p.2)
    (hP : P' g' st2.data) : At2 k m0 fsz Out H' B P' g' st2 rel := by
  have hreq := regions_congr hrs hg
  have hrB : (B.envAt k g' st2.data).regions = (A.envAt k g st.data).regions := hreq
  have hbase : ∀ r, (B.envAt k g' st2.data).base r = (A.envAt k g st.data).base r := fun r ↦ by
    unfold Env.base; rw [hrB]
  have hwf : (B.envAt k g' st2.data).WFRo :=
    ⟨fun r b n h ↦ hA.wf.noWrap r b n (hrB ▸ h),
      fun r b n h i hi ↦ hmap r b n (hrB ▸ h) i hi,
      fun r r' b b' n n' hro' hne h1 h2 ↦ hA.wf.disjointOf r r' b b' n n'
        (by show r ∉ A.ro; rw [← hro]; exact hro') hne (hrB ▸ h1) (hrB ▸ h2)⟩
  refine ⟨hpc, hA.fixed.of_low hlow, hwf, Cut2.match_of hreg hwd (fun p hp ↦ ?_) hal hvr hbd,
    hk, ?_, fun r b n hr hnb ↦ hA.outer r b n (hreq ▸ hr) (hborn ▸ hnb),
    fun r hr b n hb ↦ hA.born r (hborn ▸ hr) b n (hreq ▸ hb), hP⟩
  · show (B.envAt k g' st2.data).base p.2 = _
    rw [hbase]
    rw [hlab] at hp
    exact hA.m.labels p.1 p.2 (hlu p hp)
  · refine (hA.frame.trans hs).mono fun a h ↦ ?_
    rcases h with (h | h | h | h) | h
    · exact hcov a (.inl h)
    · exact hcov a (.inr (.inl h))
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · exact hcov a (.inr (.inr h))

end

end ProverX64V3Clmul.KeccakGkr.Prove
