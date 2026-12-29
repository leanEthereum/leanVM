module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.LoopHead
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Exit

/-!
# `quicksort`'s partition loop: the pivot

`md_step`: below `64` words the median of `cur`'s words `0`, `4 (n / 8)`, `7 (n / 8)`, the third's
bounds check's panic refuted (`pk`); `m3r_step`: `median3_rec`'s pivot (`pk`); `d0_step`: after eager
`drift::sort`, the return (`x`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

theorem frameCut_pk : FrameCut pk := ⟨rfl, fun q hq => by simpa [pk] using hq⟩

/-- The limit's low 32 bits, the limit. -/
theorem ev_trunc32 [Kraken.Labels] {E : Env} {a : Sym} {ℓ : Nat} (ha : a.eval E = BitVec.ofNat 64 ℓ)
    (hℓ : ℓ < 2 ^ 32) : (Sym.un .trunc .W32 a).eval E = BitVec.ofNat 64 ℓ := by
  show UnOp.apply .trunc .W32 (a.eval E) = _
  rw [ha]
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : ℓ < 2 ^ 64), Nat.mod_eq_of_lt hℓ, Nat.mod_eq_of_lt (by omega)]

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **`pk`'s regions**: the pivot's word, `cur`'s word `pp`, born. -/
theorem pk_regs (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64}
    {A cur B : List Nat} (hperm : (A ++ cur ++ B).Perm xs) (hclo : Clo m0 e c g)
    (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128)
    (e22 : g 22 = reg m0 .rdi + BitVec.ofNat 64 (8 * A.length)) {pp : Nat} (hpv : Piv cur pp g) :
    RegsOk σ S m0 pk g ∧ BornApart pk g := by
  refine regs_of hpre hclo e17 rfl (by decide) (by decide) (fun r hr b n hbr => ?_)
    (fun r r2 b b2 n n2 hlt hr hr2 _ _ => ?_)
  · match r, hbr with
    | 5, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      show RegionOk σ S m0 pk 5 (g 26) (8 * 1)
      rw [hpv.2, e22]
      exact cur_born hpre hperm (m := 1) (by decide) (by decide) (by decide) (by have := hpv.1; omega)
    | r + 6, hbr => cases hbr
  · simp only [pk, List.mem_cons, List.not_mem_nil, or_false] at hr hr2
    omega

/-- **A leaf at `pk`**: from a frame cut that writes the frame only, with the loop's facts and a
pivot at the next ghosts. -/
theorem to_pk (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A' : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A' (Pq rt σ S m0 A' Q) g st (rtRel σ.own))
    (hcA : FrameCut A') (hbA : BornVS m0 A' g) (hm : Match (A'.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + pk.i)) {σ' : List (Nat × Sym)}
    (hok : edgeOkF 18 σ' A' pk 5 Sy (writable A') = true) (hw : writesWithin Sy [(0, 0, 128)] = true)
    {ℓ : Nat} {A cur B : List Nat}
    (hlf : LF L ℓ m0 sizes xs A cur B e c (gOf σ' (A'.envAt k g st.data)) st.data) (hℓ0 : 1 ≤ ℓ)
    {pp : Nat} (hpv : Piv cur pp (gOf σ' (A'.envAt k g st.data))) :
    At2 k m0 128 (Out σ S m0) (Hv m0) pk (Pq rt σ S m0 pk (PPK L ℓ m0 sizes xs A cur B e c))
      (gOf σ' (A'.envAt k g st.data)) st' (rtRel σ.own) := by
  obtain ⟨hww, hfx⟩ := ww_of_edgeOkF hok
  set g' := gOf σ' (A'.envAt k g st.data) with hg'
  have e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 128 := by
    rw [← base17 hA]
    show (sv σ' 17).eval _ = _
    rw [fixed_sv hfx (by decide)]
    rfl
  have hk' := keeps_leaf hpre hS hA hcA hbA hm hww
  obtain ⟨hreg', hba'⟩ := pk_regs hpre hlf.2.1.2.2.2.1 hlf.1 e17 hlf.2.1.1 hpv
  refine next_at hpre hS hA hcA frameCut_pk (by decide) hm hpc hok hreg' hba' (fun q hq => ?_)
    (fun q hq => by cases hq)
    ⟨hlf.keep hpre fun a ha => frame_kept hpre hS hA hcA hm hw (a := a) ha, hℓ0, pp, hpv⟩
  change q ∈ clos2 ++ _ at hq
  rcases List.mem_append.mp hq with hq | hq
  · exact clos2_al hpre (B := pk) (g := g') rfl e17 hlf.1 hk' q hq
  · simp only [List.mem_singleton] at hq
    subst hq
    show g' 26 = (pk.envAt k g' st'.data).base 5 + BitVec.ofInt 64 0
    rw [base_of (B := pk) (r := 5) (j := 26) (n := 8) rfl]
    exact (BitVec.add_zero _).symm

/-- **The median of three** (below `64` words): the third candidate's bounds check's panic
refuted; the pivot `cur`'s word `0`, `4 (n / 8)` or `7 (n / 8)` (`pk`). -/
theorem md_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) md (Pq rt σ S m0 md (PMD L ℓ m0 sizes xs A cur B e c sp))
      g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) pk (Pq rt σ S m0 pk (PPK L ℓ m0 sizes xs A cur B e c))
        g st (rtRel σ.own)) ∨ Stp st) st := by
  obtain ⟨-, -, hreg, -, ⟨⟨hlf, -, e46⟩, -, hℓ0, e44, -, -, -, -, -⟩⟩ := hA.p
  obtain ⟨hclo, ⟨e22, e23, hv, hperm, hks⟩, h33, e25, hℓ, hℓL, hanc⟩ := hlf
  obtain ⟨-, -, hn, -⟩ := pre_parts hpre
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have hnwv := (v_region hpre).1.1
  unfold NoWrap at hnwv
  rw [hn] at hnwv
  have hn8 : 8 * cur.length ≤ 2 ^ 64 := by omega
  set E := md.envAt k g st.data with hE
  have h23 : E.vars 23 = BitVec.ofNat 64 cur.length := e23
  have e25' : (Sym.un .trunc .W32 (.var 25)).eval E = BitVec.ofNat 64 ℓ := ev_trunc32 e25 hℓ
  have hvc : UsizesAt st.data.dmem (g 22) cur := by
    rw [e22]; exact (UsizesAt.split (UsizesAt.split hv).1).2
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wMd ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- `cur[7 (n / 8)]`'s bounds check: refuted
    have hj : 7 * (cur.length / 8) < cur.length := by omega
    have L7 : E.load 7 0 8 = BitVec.ofNat 64 (cur.getD (7 * (cur.length / 8)) 0) :=
      Sort4.load_elem (show E.regions[7]? = some (g 22 + BitVec.ofNat 64 (8 * (7 * (cur.length / 8))), 8)
        by rw [← e46]; rfl) hvc hj
    have hw := cur_word hpre hperm (getD_mem hj)
    refine (panic_false hc.1 ?_).elim
    show (E.load 7 0 8).toNat < (E.vars 44).toNat
    rw [L7, show E.vars 44 = g 44 from rfl, e44, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hw.2, Nat.mod_eq_of_lt (slen_lt hpre)]
    exact hw.1
  · -- the median `cur[4 (n / 8)]` or `cur[7 (n / 8)]`
    have h26 : gOf σMdPk1 E 26 = vCS.eval E ∨ gOf σMdPk1 E 26 = vBS.eval E := by
      show (Sym.ite _ vCS vBS).eval E = _ ∨ (Sym.ite _ vCS vBS).eval E = _
      show (if _ then _ else _) = _ ∨ (if _ then _ else _) = _
      split <;> simp
    have hpv : ∃ pp, Piv cur pp (gOf σMdPk1 E) := by
      rcases h26 with h | h
      · exact ⟨_, by omega, h.trans (ev_vCS rfl h23 hn8)⟩
      · exact ⟨_, by omega, h.trans (ev_vBS rfl h23 hn8)⟩
    obtain ⟨pp, hpv⟩ := hpv
    exact .done _ (.inl ⟨_, to_pk hpre hS hA frameCut_md hreg.bornVS hm hpc okMdPk1 wrMd.2.1
      ⟨hclo, ⟨e22, e23, hv, hperm, hks⟩, h33, e25', hℓ, hℓL, hanc⟩ hℓ0 hpv⟩)
  · -- the median `cur[0]`
    exact .done _ (.inl ⟨_, to_pk hpre hS hA frameCut_md hreg.bornVS hm hpc okMdPk2 wrMd.2.2
      ⟨hclo, ⟨e22, e23, hv, hperm, hks⟩, h33, e25', hℓ, hℓL, hanc⟩ hℓ0
      (pp := 0) ⟨by omega, by simp; rfl⟩⟩)

/-- **After `median3_rec`**: its pivot (`pk`). -/
theorem m3r_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) m3r (Pq rt σ S m0 m3r (PM3 L ℓ m0 sizes xs A cur B e c))
      g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) pk (Pq rt σ S m0 pk (PPK L ℓ m0 sizes xs A cur B e c))
        g st (rtRel σ.own)) ∨ Stp st) st := by
  obtain ⟨-, -, hreg, -, ⟨⟨⟨e18, e19, e20, e21, -⟩, hsub, h33, e25, hℓ, hℓL, hanc⟩, hℓ0, ⟨pp, hpv⟩, -⟩⟩ :=
    hA.p
  have hkeep := keeps_at hpre hS hA frameCut_m3r
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wM3r ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ (.inl ⟨_, to_pk hpre hS hA frameCut_m3r hreg.bornVS hm hpc
    okM3Pk wrM3r ⟨⟨e18, e19, e20, e21, load_c hpre rfl e20 hkeep⟩, hsub, h33, e25, hℓ, hℓL, hanc⟩ hℓ0
    hpv⟩), trivial⟩

/-- **After eager `drift::sort`**: `v` sorted, to the return (`x`). -/
theorem d0_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) d0 (Pq rt σ S m0 d0 (PD0 m0 sizes xs)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) x (Pq rt σ S m0 x (PX m0 sizes xs)) g st (rtRel σ.own)) ∨
        Stp st) st := by
  obtain ⟨-, -, -, -, hv⟩ := hA.p
  have e17 := base17 hA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wD0 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ (.inl ⟨gOf [] (d0.envAt k g st.data), ?_⟩), trivial⟩
  obtain ⟨hreg', hba'⟩ :=
    x_regsOk (σ := σ) (S := S) (m0 := m0) (g := gOf [] (d0.envAt k g st.data)) e17
  refine next_at hpre hS hA frameCut_d0 frameCut_x (by decide) hm hpc okD0X hreg' hba'
    (fun q hq => by cases hq) (fun q hq => by cases hq) ?_
  show UsizesAt st'.data.dmem (reg m0 .rdi) (keySort sizes xs)
  refine StackOffsets.UsizesAt.of_eq hv fun i hi =>
    frame_kept hpre hS hA frameCut_d0 hm (ww_of_edgeOkF okD0X).1 (v_vs hpre ?_)
  rw [(keySort_perm sizes xs).length_eq] at hi
  omega

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
