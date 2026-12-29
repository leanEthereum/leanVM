module

public import ProverAsm.Bus.X64.LayoutTables.Limb.S2
public import ProverAsm.Bus.X64.LayoutTables.Limb.Res
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Sum
import Elf.X64.Sym.Cfg.RtPost

/-!
# `limb`'s last `add`

`add(result, layout_limb's form, sum)` entered at the frame's 16 writes the result, outside the frame
(`fin_add`, the cut widened to the result an outer memory, `AtL.widen`). Before it, the sum is at the
frame's 176.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Limb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape coveredP hasWord live_pairwise)
open ProverAsm.Statement.TranscriptTier (NotOwned)
open ProverX64V3Clmul.Verifier.FlushesKeccakClosure6

set_option Elab.async false

@[expose] public section

/-- `layout_limb`'s form has at most three terms. -/
theorem layoutLimb_len (a b : Option Nat) (fl : Nat) (miss : Option Nat) :
    (layoutLimbRs a b fl miss).terms.length ≤ 3 := by
  unfold layoutLimbRs
  dsimp only
  generalize a.or miss = A
  generalize b.or miss = B
  split
  · split <;> simp [constant, col, FormRs.term]
  · refine (Tables.FormRs.foldl_add_length_le _ _).trans ?_
    rcases A with _ | x <;> rcases B with _ | y <;> simp [col, prod, FormRs.term]

/-- The last sum has at most eleven terms. -/
theorem fin_len (e o : Option Nat) (inOdd fill : Nat) {G : FormRs} (hG : G.terms.length ≤ 1) :
    ((limbRs e o inOdd fill).add G).terms.length ≤ 11 := by
  have h3 : (limbRs e o inOdd fill).terms.length ≤ 3 :=
    layoutLimb_len (e.map (keccakInRs + ·)) (o.map (keccakInRs + ·)) inOdd (some fill)
  exact (Tables.FormRs.add_length_le _ _).trans (by omega)

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {cell val inOdd fill : Nat}
  {e o : Option Nat} {high : Bool} {m0 : MachineData} {cp : Caps}

/-- The facts at the return's cut: the result holds `f`, its tree's blocks the call's new live blocks. -/
def PX (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (f : FormRs) (_g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  ∃ σ n, RtOk rt σ0 m0 σ d ∧ σ.live.Perm (formBlocks n ++ σ0.live) ∧
    (∀ x ∈ formBlocks n, NewBlk σ0 m0 σ d x.1 x.2) ∧ (formBlocks n).Pairwise (fun b b' => Apart b.1 b.2 b'.1 b'.2) ∧
    FormAt d.dmem (reg m0 .rdi) f n ∧ HeightsAt d.dmem (reg m0 .rdi) 1 1 ∧ NotOwned σ [(reg m0 .rdi, 24)] ∧
    d.df = false

/-- A frame range in a call's writes. -/
theorem inLim_frame (hC : Ctx 640 S [] σ0 m0) {E : Env} (hb0 : E.regions[0]? = some (frB 640 m0, 648))
    {clim : List (Nat × Nat × Nat)} {o l : Nat} (hq : (0, o, o + l) ∈ clim) (hol : o + l ≤ 648) {a : BitVec 64}
    (h : InRange (frB 640 m0 + BitVec.ofNat 64 o) l a) : InLim E clim a := by
  obtain ⟨j, h1, h2, rfl⟩ := frame_index hC hol h
  have ht := frame_toNat hC (j := j) (by omega)
  obtain ⟨hS0, hS1⟩ := hC.stack
  have := hC.hS
  have hfb0 : (frB 640 m0).toNat = (rspOf m0).toNat - 640 := rsp_sub (by omega)
  exact ⟨(0, o, o + l), hq, frB 640 m0, 648, hb0, by simp only; rw [ht, hfb0]; omega,
      by simp only; rw [ht, hfb0]; omega⟩

/-- **`add(result, layout_limb's form, sum)`**, from a cut `A` after its leaf (the forms at the frame's 128 and 176)
to the return's cut. -/
theorem fin_add (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0)
    (hcp : CapsOk S σ0 cell val inOdd fill high m0 cp) (hS : 640 ≤ S) {Sa : Nat} (hadd : FormAddSpec rt Sa)
    (hSa : formAddStack Sa + 624 ≤ S) {A : Cut2} (hAs : Std A = true) (hAl : A.rs.length ≤ 21) (hAb : A.born = [])
    (hAd : DirtyOk 640 A = true) {P0 : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtL k S σ0 m0 A P0 g st) (hgk : GK m0 cp val inOdd fill g) {Sy : SState}
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call formAddLabel 162)) {L G : FormRs} (hLs : L.Sorted)
    (hlen : (L.add G).terms.length ≤ 11)
    (hF : HQ rt σ0 m0 cp val inOdd fill (fun _ => True) (rL [(128, L), (176, G)] [128]) [] g st1.data)
    (hr0 : Sy.reg .rsp = some (.ptr 0 16)) (hr1 : Sy.reg .rdi = some (.var 5)) (hr2 : Sy.reg .rsi = some (.ptr 0 128))
    (hr3 : Sy.reg .rdx = some (.ptr 0 176)) {lim : List (Nat × Nat × Nat)} (hlo : LimOk A lim = true)
    (hok : callOk2 [] [] [] A cX 21 Sy lim [(0, 0, 16), (0, 128, 152), (0, 176, 200)] [] = true)
    (hcv : (A.dirty ++ lim ++ [(0, 0, 16), (0, 128, 152), (0, 176, 200)]).all
      (coveredP [] (exOf [] []) A cX 21) = true) :
    Eventually (step1 Host.exe) (fun st2 => AtR k S σ0 m0 cX (PX rt σ0 m0 (L.add G))
      (gC [] [] [] (A.envAt k g st.data) st2.data) st2 ∨ AtStop st2) st1 := by
  have hC := ctx h hS
  have hstd := stdK h hcp hC hA hAs hgk
  have hres := res_out h hcp hC hA hAs hgk.1 hAl
  have hA' := AtL.widen hA hres
  obtain ⟨hdf, -, -, σ, s, hrt, hperm, hnb, hat⟩ := hF
  obtain ⟨s0, t0, t1, hat0, hf0, hf1, -, hl0, hbs, hz0, -⟩ := hat.pop2 (rk := rL [] [128]) (a := (128, L))
    (b := (176, G))
  have hs0 : GShape.blocks (rL [] [128]) s0 = [] := by
    have ht0 : s0.t = [] := List.length_eq_zero_iff.mp hat0.1.1.1
    have hv0 : s0.vecs = [] := List.length_eq_zero_iff.mp hat0.1.2.1
    have hf00 : s0.forms = [] := List.length_eq_zero_iff.mp hl0
    simp [GShape.blocks, Tables.tabsBlocks, ht0, hv0, hf00]
  have hbs' : GShape.blocks (rL [(128, L), (176, G)] [128]) s = formBlocks t0 ++ formBlocks t1 := by
    rw [show GShape.blocks (rL [(128, L), (176, G)] [128]) s = _ from hbs, hs0, List.nil_append]
  rw [hbs'] at hperm hnb
  simp only [List.nil_append] at hperm hnb
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hkm : KeptMine σ0 S m0 st1.data := keptMine_leaf hC hA hAd hm (callOk2_within hok) hlo
  have hreg : ∀ (r : Reg64) (o : Nat), Sy.reg r = some (.ptr 0 o) →
      reg st1.data r = frB 640 m0 + BitVec.ofNat 64 o := fun r o h' => (hm.regs r _ h').trans (hstd.ptr o)
  have hrsp1 : rspOf st1.data = frB 640 m0 + BitVec.ofNat 64 16 := hreg .rsp 16 hr0
  have hrdi1 : reg st1.data .rdi = reg m0 .rdi := (hm.regs .rdi _ hr1).trans (hA.fixed.regs .rdi)
  have hrsi1 := hreg .rsi 128 hr2
  have hrdx1 := hreg .rdx 176 hr3
  have hpw := live_pairwise hrt hperm
  have hpwg : (formBlocks t0 ++ formBlocks t1).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 :=
    hpw
  have hPc : FormAddPre rt (formAddStack Sa) σ L G t0 t1 st1.data :=
    formAddPreR h hC hSa hrt hrsp1 hk0 hkm hdf (by decide) (by decide) hrdi1 hrsi1 hrdx1 hf0 hLs hf1
      (fun x hx => ⟨hperm.mem_iff.mpr (List.mem_append_left _ hx), hnb x hx⟩) hpwg
  have hb0 := hstd.frame' (k := k) (d := st.data)
  have hbl : BlkIn 21 A g (formBlocks t0 ++ formBlocks t1) := blkIn21 hAl hAb
  have hSr : formAddStack Sa + (640 - 16) ≤ S := hSa
  have hnbG := hnb
  refine At2.callS hA' hm hpc (Pc := FormAddPre rt (formAddStack Sa) σ L G t0 t1)
    (Qc := FormAddPost rt (formAddStack Sa) σ L G t0 t1) (hadd _ σ L G t0 t1 le_rfl) hPc rfl (σ := [])
    (res := []) (resM := []) (cp := [])
    (Rc := fun a => σ.own a ∨ (scratch st1.data (formAddStack Sa) a ∧ ¬InRange (frB 640 m0) 16 a) ∨
      (st1.data.dmem.get? a).isNone ∨ InRegions (formBlocks t0 ++ formBlocks t1) a ∨ InRange (reg m0 .rdi) 24 a)
    (H' := Hp σ0 m0) (P' := PX rt σ0 m0 (L.add G)) hok fun st2 hq => ?_
  obtain ⟨σ', n, hpost, hform, hswap, hhand, hpwn, hkept, -, hno, hdf2, hhk⟩ := hq
  rw [hrdi1, hrsi1, hrdx1] at hpost
  rw [hrdi1] at hform hno
  rw [hrsi1, hrdi1] at hkept
  have hgone : ∀ {a}, InRegions (formBlocks t0 ++ formBlocks t1) a → (σ0.own a ∨ Unm m0 a) := fun ha =>
    (newBlk_byte hC hnbG ha).1
  refine ⟨⟨hpost.2.2.2.1.mono fun a h' => ?_, fun a h' => ?_, fun r b n' hb i hi h' => ?_,
      hpost.keepGive.map_rt fun p h => h.elim (fun h => ⟨.inl h, hrt.2 p h⟩) fun h =>
        ⟨.inr (.inr (.inr (.inl h))), hgone h⟩, hpost.1.1⟩,
    (fun c hc => nomatch hc), fresh2_none (Nat.le_of_ble_eq_true rfl), (fun q hq => by cases hq),
    (fun q hq => by cases hq), fun a h' => ?_, ?_⟩
  · -- the call's footprint
    rcases h' with h' | h' | h' | h'
    · exact .inr (.inl (.inl h'))
    · by_cases hn : InRange (frB 640 m0) 16 a
      · exact .inl (inLim_frame hC hb0 (o := 0) (l := 16) List.mem_cons_self (by decide) (by
          rw [BitVec.add_zero]; exact hn))
      · exact .inr (.inl (.inr (.inl ⟨h', hn⟩)))
    · rcases h' with h' | h' | h' | h'
      · exact .inr (.inl (.inr (.inr (.inr (.inr h')))))
      · exact .inl (inLim_frame hC hb0 (o := 128) (l := 24) (by simp) (by decide) h')
      · exact .inl (inLim_frame hC hb0 (o := 176) (l := 24) (by simp) (by decide) h')
      · exact .inr (.inl (.inr (.inr (.inr (.inl h')))))
    · exact .inr (.inl (.inr (.inr (.inl h'))))
  · -- outer memory or not data memory at the entry
    rcases h' with h' | ⟨h', hn⟩ | h' | h' | h'
    · rcases hrt.2 a h' with h' | h'
      · exact .inl (.inl h')
      · exact .inr h'
    · exact .inl ((scratch_outD hC (d := 16) (by decide) hSr hrsp1 h' hn).imp_right
        (Or.imp_right fun h => absurd h not_inRegions_nil))
    · exact (hk0.isNoneRt h').imp_left .inl
    · rcases hgone h' with h' | h'
      · exact .inl (.inl h')
      · exact .inr h'
    · exact .inl (.inr (.inr ⟨_, List.mem_cons_self, h'⟩))
  · -- apart from the cut's regions
    have hmiss := rc_missD hC (d := 16) (by decide) hSr hA hstd hrt hrsp1 hk1 hnbG hbl r b n' hb i hi
    rcases h' with h' | h' | h' | h' | h'
    · exact hmiss (.inl h')
    · exact hmiss (.inr (.inl h'))
    · exact hmiss (.inr (.inr h'))
    · have hr21 := regions_lt (B := A.toCut) (show (A.regions g)[r]? = some (b, n') from hb)
      rcases Nat.eq_zero_or_pos r with rfl | h0
      · have hb' : (A.regions g)[0]? = some (b, n') := hb
        rw [hstd.frame, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        exact frame_not_new hC hnbG hi h'
      · exact mine_not_new hnbG (hstd.mine r b n' h0 (by omega) (by rw [hAb]; simp) hb i hi) h'
    · exact hres r b n' hb i hi h'
  · -- the frame grows
    rcases h' with ⟨q, hq, b, sz, hb, h1, h2⟩ | h'
    · have hcq := List.all_eq_true.mp hcv q hq
      simp only [coveredP, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcq
      rcases hcq with ⟨⟨-, hpq⟩, -⟩ | hcq
      · rw [hAb] at hpq; cases hpq
      · exact .inl (covered_spec (gC_gok _ _ _ _ _) hcq ⟨q, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)
    · exact .inr (.inl h')
  · -- the result
    obtain ⟨rest, hr1, hr2⟩ := hswap
    have hrest : rest.Perm σ0.live := (List.perm_append_left_iff _).mp (hr1.symm.trans hperm)
    have hown' : ∀ a, σ'.own a → σ0.own a ∨ Unm m0 a := fun a ha => by
      rcases hpost.2.2.2.2.1 a ha with h' | h' | h'
      · exact hrt.2 a h'
      · exact (hk0.isNoneRt h')
      · rcases h' with h' | h' | h' | h'
        · exact absurd ha (hno a ⟨_, List.mem_cons_self, h'⟩)
        · exact absurd ha (hno a ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by rw [hrsi1]; exact h'⟩)
        · exact absurd ha (hno a ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
            by rw [hrdx1]; exact h'⟩)
        · exact hgone h'
    refine ⟨σ', n, ⟨hpost.rtAt, hown', hrt.hole.trans hhk,
    hpost.threads.1.trans hrt.threads.1, hpost.threads.2.trans hrt.threads.2⟩,
      hr2.trans (hrest.append_left _),
      fun x hx => ⟨(hhand x hx).1, (hhand x hx).2.1, fun i hi => ⟨?_, ((hhand x hx).2.2 i hi).2.1⟩⟩, hpwn, hform,
      ?_, fun p ⟨r, hr, hp⟩ => hno p ⟨r, List.mem_cons.mpr (.inl (List.mem_singleton.mp hr)), hp⟩, hdf2⟩
    · rcases ((hhand x hx).2.2 i hi).1 with h' | h' | h'
      · exact hrt.2 _ h'
      · exact (hk0.isNoneRt h')
      · exact hgone h'
    · have h0 : HeightsAt st2.data.dmem (reg m0 .rdi) 1 0 :=
        hkept (.inl (hz0 (List.mem_singleton_self _))) hlen
      exact fun i hi => by
        obtain ⟨x, hx, hle⟩ := h0 i hi
        exact ⟨x, hx, by omega⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Limb
