module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.RevCopy
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Anc
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sorts

/-!
# `quicksort`'s first partition: the copy's end

When the right part's copy is done, `cur` holds the left part, then the right part. With no left
part the code goes to the equal partition (`done_eq0`): every word of `cur` is at least the pivot.
Otherwise it calls itself on the right part with the limit less one and the pivot's frame word as the
ancestor (`rec_pre`, `rec_at`), and returns to `rq` with the right part sorted (`PRQ`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

/-- **After the recursion on the right part** (`rq`): `cur`'s words the left part, then the right
part sorted; the left count (ghost 32), not zero. -/
def PRQ [Kraken.Labels] (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat) (e c : BitVec 64)
    (pp : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Clo m0 e c g ∧
    SubW m0 sizes xs A cur B (cur.filter (qP sizes cur pp) ++
      keySort sizes (cur.filter fun x => !qP sizes cur pp x)) g d ∧
    33 ≤ cur.length ∧ g 25 = BitVec.ofNat 64 ℓ ∧ ℓ < 2 ^ 32 ∧ ℓ ≤ L ∧ Anc m0 sizes cur g ∧ 1 ≤ ℓ ∧
    g 32 = BitVec.ofNat 64 (cur.filter (qP sizes cur pp)).length ∧
    0 < (cur.filter (qP sizes cur pp)).length

theorem frameCut_rq : FrameCut rq := ⟨rfl, fun q hq => by simpa [rq, cpCut] using hq⟩

/-- The limit less one, in 32 bits. -/
theorem ev_lim1 [Kraken.Labels] {E : Env} {ℓ : Nat} (h : E.vars 25 = BitVec.ofNat 64 ℓ) (h1 : 1 ≤ ℓ)
    (h32 : ℓ < 2 ^ 32) : lim1S.eval E = BitVec.ofNat 64 (ℓ - 1) := by
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .sub .W32 (E.vars 25) (BitVec.ofNat 64 1)).toNat = _
  rw [h]
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_sub,
    BitVec.toNat_ofNat]
  omega

/-- Regions apart from each other, appended. -/
theorem regions_append [Kraken.Labels] {σ : RtState} {m : MachineData} {S : Nat} {rs rs' : List (BitVec 64 × Nat)}
    (h : Regions σ m S rs) (h' : Regions σ m S rs')
    (hap : ∀ x ∈ rs, ∀ y ∈ rs', Apart x.1 x.2 y.1 y.2) : Regions σ m S (rs ++ rs') :=
  ⟨fun r hr => (List.mem_append.mp hr).elim (h.1 r) (h'.1 r), List.pairwise_append.mpr ⟨h.2, h'.2, hap⟩⟩

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- The frame's byte `o` (`o ≤ 128`). -/
theorem frame_slot (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {o : Nat}
    (ho : o ≤ 128) :
    (rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - 128 + o := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  rw [toNat_add_ofNat _ _ (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]; omega),
      ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]

/-- **The recursion's frame words**, the stack argument `e` and the ancestor pivot: regions of a
callee entered at the frame's base, apart from every range off the entry's stack. -/
theorem slots_regions (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {S' : Nat}
    (hS' : S' + 128 ≤ S) {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 128) :
    Regions σ d S' [(rspOf d + 8#64, 8), (rspOf d + BitVec.ofNat 64 72, 8)] ∧
      ∀ x : BitVec 64 × Nat, OffStack m0 S x.1 x.2 →
        ∀ y ∈ [(rspOf d + 8#64, 8), (rspOf d + BitVec.ofNat 64 72, 8)], Apart x.1 x.2 y.1 y.2 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h8 := frame_slot hpre hS (o := 8) (by omega)
  have h72 := frame_slot hpre hS (o := 72) (by omega)
  have h128 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 128) (by omega)
  have hsub : (rspOf m0 - BitVec.ofNat 64 128 - BitVec.ofNat 64 S').toNat =
      (rspOf m0).toNat - 128 - S' := by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by rw [h128]; omega), h128]
  rw [hd]
  have hslot : ∀ o, 8 ≤ o → o ≤ 128 → (rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 o).toNat =
      (rspOf m0).toNat - 128 + o → OffStack d S' (rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 o) 8 ∧
        (∀ i < 8, ¬σ.own (off (rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 o) i)) ∧
        GotApart (rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 o) 8 := fun o ho8 ho h => by
    refine ⟨⟨by unfold NoWrap; omega, by unfold Apart; rw [hd, hsub, h]; omega⟩, fun i hi => ?_,
      fun l hl j hj hin => ?_⟩
    · have ht : (off (rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 o) i).toNat =
          (rspOf m0).toNat - 128 + o + i := by rw [off, toNat_add_ofNat _ _ (by omega), h]
      exact (frame_ok hpre hS (a := off (rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 o) i)
        (by omega) (by omega)).2.2
    · rw [inRange_iff (by omega), h] at hin
      exact hpre.1.2.2.2.2.2 l hl j hj
        (frame_ok hpre hS (a := gotAddr l + BitVec.ofNat 64 j) (by omega) (by omega)).1
  refine ⟨⟨fun r hr => ?_, List.pairwise_pair.mpr (by unfold Apart; rw [h8, h72]; omega)⟩,
    fun x hx y hy => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hslot 8 (by omega) (by omega) h8
    · exact hslot 72 (by omega) (by omega) h72
  · have hap := hx.2
    unfold Apart at hap ⊢
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0] at hap
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · simp only; rw [h8]; omega
    · simp only; rw [h72]; omega

/-- **The recursion's precondition** on the right part `R` of `cur`, `v` holding `A ++ R ++ B`: the
scratch, the limit `L'`, `e` as the stack argument, the ancestor the pivot `p`, at most every word of
`R`, in the frame. -/
theorem rec_pre (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {S' L' : Nat}
    (hS' : S' + 128 ≤ S) {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 128)
    (hk : KeptRel (rtRel σ.own) m0.dmem d.dmem) (hinv : rt.Inv σ d.dmem) (hdf : d.df = false)
    (hkeep : Keeps σ S m0 d.dmem) {A R B : List Nat} (h0 : 0 < R.length)
    (hv : UsizesAt d.dmem (reg m0 .rdi) (A ++ R ++ B)) (hperm : (A ++ R ++ B).Perm xs)
    (hrdi : reg d .rdi = reg m0 .rdi + BitVec.ofNat 64 (8 * A.length))
    (hrsi : reg d .rsi = BitVec.ofNat 64 R.length) (hrdx : reg d .rdx = reg m0 .rdx)
    (hrcx : reg d .rcx = reg m0 .rcx) (hr8 : (reg d .r8).toNat % 2 ^ 32 ≤ L')
    (hr9 : reg d .r9 = rspOf d + BitVec.ofNat 64 72) (he : UsizeAt d.dmem (rspOf d + 8#64) e.toNat)
    {p : Nat} (hp : UsizeAt d.dmem (rspOf d + BitVec.ofNat 64 72) p) (hps : p < sizes.length)
    (hpR : ∀ x ∈ R, KeyLe sizes p x) :
    QuicksortPre rt S' σ L' sizes R e c sp d := by
  obtain ⟨-, -, hn, -, -, hms, hk48, h48, -⟩ := pre_parts hpre
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hlen : (A ++ R ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have hnwv := (v_region hpre).1.1
  unfold NoWrap at hnwv
  rw [hn] at hnwv
  have h72 : (rspOf d + BitVec.ofNat 64 72).toNat = (rspOf m0).toNat - 128 + 72 := by
    rw [hd]; exact frame_slot hpre hS (by omega)
  have hne : rspOf d + BitVec.ofNat 64 72 ≠ 0 := fun h => by
    rw [h, show (0 : BitVec 64).toNat = 0 from rfl] at h72; omega
  have hanc : ancRegion (rspOf d + BitVec.ofNat 64 72) = [(rspOf d + BitVec.ofNat 64 72, 8)] := by
    unfold ancRegion; exact ite_eq_right_iff.mpr fun h => absurd h hne
  obtain ⟨hrs, hpw⟩ := cur_rs hpre h0 hperm
  have hsub : [(reg m0 .rdi + BitVec.ofNat 64 (8 * A.length), 8 * R.length),
      (reg m0 .rdx, 8 * (reg m0 .rcx).toNat), (sp, 8 * sizes.length), (e, 8), (c, 16)].Sublist
      ((reg m0 .rdi + BitVec.ofNat 64 (8 * A.length), 8 * R.length) ::
        (reg m0 .rdx, 8 * (reg m0 .rcx).toNat) :: rsMine sizes sp e c m0) :=
    .cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))))
  obtain ⟨hsl, hsap⟩ := slots_regions hpre hS hS' hd
  have hsplit : ∀ a b c d e f g : BitVec 64 × Nat,
      [a, b, c, d, e, f] ++ [g] = [a, b, c, d, e] ++ [f, g] := fun _ _ _ _ _ _ _ => rfl
  unfold QuicksortPre
  simp only [hrdi, hrsi, hrdx, hrcx, hr9, hanc, hsplit]
  refine ⟨callee_rtPre hpre hS' hd hk hkeep hinv, (UsizesAt.split (UsizesAt.split hv).1).2, ?_,
    fun x hx => (cur_word hpre hperm hx).1, cur_nodup hpre hperm,
      fun i hi => hk.getRt (VS.ok hpre (Or.inr (inRange_lt hi))).1 (hms i hi),
    by omega, h48, hr8, he, clos_of hpre hkeep, .inr ⟨p, hp, hps, hpR⟩,
    regions_append (callee_regions hpre hS' hd (fun x hx => hrs x (hsub.subset hx)) (hpw.sublist hsub))
      hsl (fun x hx y hy => hsap x (hrs x (hsub.subset hx)).1 y hy), hdf, ?_⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · have := v_end hpre
    rw [toNat_add_ofNat _ _ (by omega)]
    omega

/-- **The recursion on the right part** from a copy's call leaf (`RecCall`), the copy done: it returns
to `rq` with the right part sorted. -/
theorem rec_at (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {Sr N : Nat}
    (hSr : Sr + 128 ≤ S) (hqs : QuicksortLeS Stp rt Sr (L - 1) N) (hN : xs.length ≤ N)
    {A' : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st1 : MachineState} {Sy : SState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A' (Pq rt σ S m0 A' Q) g st (rtRel σ.own)) (hcA : FrameCut A')
    (hrs2 : A'.rs[2]? = some (19, 8)) (hw72 : (⟨0, 72, 8, .var 28⟩ : Write) ∈ A'.words)
    (hm : Match (A'.envAt k g st.data) Sy st1.data) (hcall : RecCall Sy)
    {i : Nat} (hpc : Stop.Ok (A'.envAt k g st.data) k st1 (.call quicksortLabel i)) (hi : rq.i = i)
    {clim : List (Nat × Nat × Nat)} (hok : callOk2 [] [] [] A' rq 5 Sy (writable A') clim [] = true)
    (hcl : ∀ r b n, (A'.regions g)[r]? = some (b, n) → r ∈ A'.born → ∀ i < n,
      InLim (A'.envAt k g st.data) clim (b + BitVec.ofNat 64 i))
    (hclv : ∀ a, InLim (A'.envAt k g st.data) clim a → VS m0 a)
    {ℓ pp : Nat} {A cur B : List Nat}
    (hP : PRW (qP sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp
      (cur.filter fun x => !qP sizes cur pp x).length g st1.data)
    (hl0 : 0 < (cur.filter (qP sizes cur pp)).length) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g', At2 k m0 128 (Out σ S m0) (Hv m0) rq
        (Pq rt σ S m0 rq (PRQ L ℓ m0 sizes xs A cur B e c pp)) g' st2 (rtRel σ.own)) ∨ Stp st2) st1 := by
  obtain ⟨hdf, hinv, hregA, -, -⟩ := hA.p
  obtain ⟨⟨hclo, ⟨e22, e23, hv, hperm, hks⟩, h33, e25, hℓ, hℓL, hanc, hℓ0, hpv, e28, -, -, e32, -⟩,
    e66, -⟩ := hP
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, a8, a9, hW8, hn72⟩ := hcall
  rw [rcopy_all] at hv
  have hlr := List.length_eq_length_filter_add (l := cur) (qP sizes cur pp)
  have hlt := left_lt (sizes := sizes) hpv.1
  set lft := cur.filter (qP sizes cur pp) with hlft
  set R := cur.filter (fun x => !qP sizes cur pp x) with hR
  have hR0 : 0 < R.length := by omega
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have hv2 : UsizesAt st1.data.dmem (reg m0 .rdi) (A ++ lft ++ R ++ B) := by
    simpa only [List.append_assoc] using hv
  have hperm2 : (A ++ lft ++ R ++ B).Perm xs := by
    have h1 := List.Perm.append_left A ((split_perm (qP sizes cur pp) cur).append_right B)
    simp only [List.append_assoc] at h1 hperm ⊢
    exact h1.trans hperm
  set E := A'.envAt k g st.data with hE
  have e17 := base17 hA
  have hkeep := keeps_at hpre hS hA hcA
  have hww := (ww_of_callOk2 hok).1
  have hkeep1 := keeps_leaf hpre hS hA hcA hregA.bornVS hm hww
  have hk01 : KeptRel (rtRel σ.own) m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hrsp1 := ScratchSort.rsp_at hA hcA hm a1
  have rdi1 : reg st1.data .rdi = reg m0 .rdi + BitVec.ofNat 64 (8 * (A ++ lft).length) := by
    rw [show reg st1.data .rdi = (add64 (.var 22) (mul8 (.var 32))).eval E from hm.regs .rdi _ a2,
      ev_add, ev_mul8]
    show g 22 + g 32 * BitVec.ofNat 64 8 = _
    rw [e22, e32, ofNat_mul8', addr_add, List.length_append, Nat.mul_add]
  have rsi1 : reg st1.data .rsi = BitVec.ofNat 64 R.length := (hm.regs .rsi _ a3).trans e66
  have rdx1 : reg st1.data .rdx = reg m0 .rdx := (hm.regs .rdx _ a4).trans (hA.fixed.regs .rdx)
  have rcx1 : reg st1.data .rcx = reg m0 .rcx := (hm.regs .rcx _ a5).trans (hA.fixed.regs .rcx)
  have r81 : (reg st1.data .r8).toNat % 2 ^ 32 ≤ L - 1 := by
    rw [show reg st1.data .r8 = lim1S.eval E from hm.regs .r8 _ a8, ev_lim1 e25 hℓ0 hℓ,
      BitVec.toNat_ofNat]
    omega
  have hb0 : E.regions[0]? = some (g 17, 136) := by
    show (A'.regions g)[0]? = _
    rw [Cut.regions_get, hcA.1]; rfl
  have r91 : reg st1.data .r9 = rspOf st1.data + BitVec.ofNat 64 72 := by
    rw [show reg st1.data .r9 = (Sym.ptr 0 72).eval E from hm.regs .r9 _ a9, hrsp1, ← e17]
    show E.base 0 + BitVec.ofInt 64 72 = _
    rw [base_of (B := A') (j := 17) (n := 136) hcA.1]
    rfl
  have he1 : UsizeAt st1.data.dmem (rspOf st1.data + 8#64) e.toNat := by
    have := Coarsen.usize_leaf hm hb0 (off := 8) (by omega) hW8
    rw [show (Sym.load 2 0 8).eval E = E.load 2 0 8 from rfl, load_e hpre hrs2 hclo.2.1 hkeep] at this
    rw [hrsp1, ← e17]
    exact this
  have hw := cur_word hpre hperm (getD_mem hpv.1)
  have hp1 : UsizeAt st1.data.dmem (rspOf st1.data + BitVec.ofNat 64 72) (cur.getD pp 0) := by
    have := Coarsen.usize_known hA.m hm hb0 (off := 72) (by omega) hw72 hn72
    rw [show (Sym.var 28).eval E = g 28 from rfl, e28, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw.2] at this
    rw [hrsp1, ← e17]
    exact this
  have hpR : ∀ x ∈ R, KeyLe sizes (cur.getD pp 0) x := fun x hx => by
    rw [hR, List.mem_filter] at hx
    have h2 := hx.2
    simp only [qP, ltP, Bool.not_eq_true', decide_eq_false_iff_not] at h2
    exact keyLe_of_not_lt h2
  have hpre' := rec_pre hpre hS hSr hrsp1 hk01 (inv_leaf hpre hS hA hcA hregA.bornVS hm hww hinv)
    ((Coarsen.df_leaf hm).trans hdf) hkeep1 hR0 hv2 hperm2 rdi1 rsi1 rdx1 rcx1 r81 r91 he1 hp1 hw.1
    hpR (L' := L - 1)
  have e17' : gOf [] E 17 = rspOf m0 - BitVec.ofNat 64 128 := e17
  obtain ⟨hreg, hba⟩ := rs0_regsOk hpre (B := rq) (g := gOf [] E) (show rs0 ++ [] = rs0 from List.append_nil _)
      (by decide) rfl
    e17' hclo
  refine call_at hpre hS hSr hA hcA frameCut_rq (by decide) rfl hm hrsp1 hpc
    (Pc := fun m => QuicksortPre rt Sr σ (L - 1) sizes R e c sp m ∧ R.length ≤ N)
    (Qc := QuicksortPost rt Sr σ sizes R)
    (hqs σ sizes R e c sp) ⟨hpre', by omega⟩ hi hok
    (G := fun a => InRange (reg st1.data .rdi) (8 * R.length) a ∨
      InRange (reg st1.data .rdx) (8 * (reg st1.data .rcx).toNat) a)
    (fun a h => by
      rw [rdi1, rdx1, rcx1] at h
      rcases h with h | h
      · exact vs_of_within hpre hR0 (by simp only [List.length_append]; omega) h
      · exact .inr h)
    (fun r b n hr hb i hi _ => hcl r b n hr hb i hi) hclv (fun d2 h => ⟨h.1, h.2.2⟩) hreg hba
    (fun d2 hk2 q hq => clos2_al hpre (B := rq) (g := gOf [] E) rfl e17' hclo hk2 q (by
      rw [show rq.aliases = clos2 ++ [] from rfl, List.append_nil] at hq; exact hq))
    fun d2 hq2 _ hso => ?_
  refine ⟨hclo, ⟨e22, e23, ?_, hperm, hks⟩, h33, e25, hℓ, hℓL, hanc, hℓ0, e32, hl0⟩
  have hs : UsizesAt d2.dmem (reg m0 .rdi + BitVec.ofNat 64 (8 * (A ++ lft).length)) (keySort sizes R) := by
    rw [← rdi1]; exact hq2.2.1
  have hv' := usizes_mid hv2 (keySort_perm sizes R).length_eq (fun i hi hout => by
    simp only [List.length_append] at hi hout
    refine v_out_kept hpre hso hk01 (a := (A ++ lft).length) (m := R.length) hR0
      (by simp only [List.length_append]; omega) (fun x h => ?_) (by omega)
      (by simp only [List.length_append]; omega)
    rcases h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl (callee_scratch hpre hSr hrsp1 h).2.2)
    · rw [rdi1, rdx1, rcx1] at h
      rcases h with h | h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h)))) hs
  simpa only [List.append_assoc] using hv'

/-- **The copy done with no left part**: the equal partition (`eq0`), every word of `cur` at least
the pivot. -/
theorem done_eq0 (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A' : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A' (Pq rt σ S m0 A' Q) g st (rtRel σ.own))
    (hcA : FrameCut A') (hm : Match (A'.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + eq0.i)) (hok : edgeOkF 18 [] A' eq0 5 Sy (writable A') = true)
    {ℓ pp : Nat} {A cur B : List Nat}
    (hP : PRW (qP sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp
      (cur.filter fun x => !qP sizes cur pp x).length g st'.data)
    (hl0 : (cur.filter (qP sizes cur pp)).length = 0) :
    At2 k m0 128 (Out σ S m0) (Hv m0) eq0 (Pq rt σ S m0 eq0 (PEQ0 L ℓ m0 sizes xs A cur B e c sp pp))
      (gOf [] (A'.envAt k g st.data)) st' (rtRel σ.own) := by
  obtain ⟨-, -, hregA, -, -⟩ := hA.p
  obtain ⟨⟨hclo, ⟨e22, e23, hv, hperm, hks⟩, h33, e25, hℓ, hℓL, hanc, hℓ0, hpv, e28, e43, e44, -, -⟩,
    -, -⟩ := hP
  have hnil : cur.filter (qP sizes cur pp) = [] := List.length_eq_zero_iff.mp hl0
  have hall : ∀ x ∈ cur, qP sizes cur pp x = false := fun x hx => by
    by_contra h
    have : x ∈ cur.filter (qP sizes cur pp) := List.mem_filter.mpr ⟨hx, by simpa using h⟩
    rw [hnil] at this
    cases this
  have hself : (cur.filter fun x => !qP sizes cur pp x) = cur :=
    List.filter_eq_self.mpr fun x hx => by simp [hall x hx]
  rw [rcopy_all, hnil, hself, List.nil_append] at hv
  set E := A'.envAt k g st.data with hE
  have hk' := keeps_leaf hpre hS hA hcA hregA.bornVS hm (ww_of_edgeOkF hok).1
  have e17' := e17_edge hA hok
  obtain ⟨hreg', hba'⟩ := eq0_regs hpre (g := gOf [] E) hperm hclo e17' e22 hpv
  refine next_at hpre hS hA hcA frameCut_eq0 (by decide) hm hpc hok hreg' hba' (fun q hq => ?_)
    (fun q hq => by cases hq)
    ⟨⟨hclo, ⟨e22, e23, hv, hperm, hks⟩, h33, e25, hℓ, hℓL, hanc⟩, hℓ0, hpv, e28, fun x hx => ?_, e43,
      e44⟩
  · change q ∈ clos2 ++ _ at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact clos2_al hpre (B := eq0) rfl e17' hclo hk' q hq
    simp only [pvAl, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact al_var (B' := eq0) (r := 5) 8 rfl
    · show (add64 (.var 22) pp8S).eval (eq0.envAt k (gOf [] E) st'.data) =
        (eq0.envAt k (gOf [] E) st'.data).base 5 + BitVec.ofInt 64 0
      rw [base_of (B := eq0) (r := 5) (j := 26) (n := 8) rfl, ev_add]
      show g 22 + (g 26 - g 22) = g 26 + 0#64
      rw [BitVec.add_zero, add_sub_cancel]
  · have h := hall x hx
    simp only [qP, ltP, decide_eq_false_iff_not] at h
    exact keyLe_of_not_lt h

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
