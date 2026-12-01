module

public import X86.Auto.RoundArp

/-!
# `Sumcheck::round`: the join, the coefficients written, the call to `add_round_poly`
-/

namespace X86.Auto.Rnd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit
  X86.Pilot.ProverTr X86.Auto.V X86.Code.F.Round_2cec2052
open X86.Pilot.Round (selfOf psOf oneP t0 t1 t2 ch0 ch1 nv sent gF someOf z0 z1 o0 o1 i0 i1 v0 v1 invR prodN c1lo c1hi)
open X86.Pilot.KeccakF (rcL rcBytes tbl)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- Back from `add_round_poly` (cut 4): `c1`, `c2` sent. -/
def I4 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 18 = rspOf m + BitVec.ofNat 64 8 ∧ Ps m (t1 m) (sent m) d.dmem ∧ SameOn m.dmem d.dmem (selfOf m, 40) ∧
    Cf m d.dmem

def AtC4 (k : Nat) (m : MachineData) (st : MachineState) : Prop :=
  ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 112 (OA m ++ J) c4 (I4 m) g st

/-- **The coefficients the join's leaf wrote**, read off its state. -/
theorem cfLeaf {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2H k (E0 m) 112 (OA m ++ J) c3 (I3 m) g st) {S : SState} (hm : Match (c3.envAt k g st.data) S st1.data)
    (h16 : loadSym S.mem 0 16 8 = .var 3) (h24 : loadSym S.mem 0 24 8 = .var 2)
    (h32 : loadSym S.mem 0 32 8 = .bin .xor .W64 (.var 30) (.var 9))
    (h40 : loadSym S.mem 0 40 8 = .bin .xor .W64 (.var 32) (.var 31)) (h48 : loadSym S.mem 0 48 8 = .var 9)
    (h56 : loadSym S.mem 0 56 8 = .var 31) : Cf m st1.data.dmem := by
  obtain ⟨h18, h31, hlo, hhi, -⟩ := hA.p
  have hfx := hA.fixed
  have e17 : g 17 = rspOf m - BitVec.ofNat 64 112 := Fixed.frame (m0 := E0 m) hfx
  have e3 : g 3 = z0 m := Fixed.rdx (m0 := E0 m) hfx
  have e2 : g 2 = z1 m := Fixed.rcx (m0 := E0 m) hfx
  have e9 : g 9 = i0 m := Fixed.r9 (m0 := E0 m) hfx
  have hr0 : c3.rs[0]? = some (17, 120) := by decide
  have w := fun {o : Nat} {t : Sym} (ho : o + 8 ≤ 120) (ht : loadSym S.mem 0 o 8 = t) =>
    At2H.leafWord hA hm (r := 0) hr0 ho ht
  have a96 : ∀ o, R 96 m + BitVec.ofNat 64 o = g 17 + BitVec.ofNat 64 (16 + o) := fun o => by
    rw [e17, BitVec.ofNat_add, ← BitVec.add_assoc]
    congr 1
    unfold R
    bv_omega
  have w0 := w (o := 16) (by decide) h16
  have w1 := w (o := 24) (by decide) h24
  have w2 := w (o := 32) (by decide) h32
  have w3 := w (o := 40) (by decide) h40
  have w4 := w (o := 48) (by decide) h48
  have w5 := w (o := 56) (by decide) h56
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, vars_envAt] at w0 w1 w2 w3 w4 w5
  have a0 : R 96 m = g 17 + BitVec.ofNat 64 16 := by
    have := a96 0
    simpa using this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a0, w0, e3]
  · rw [a96 8]
    simp only [Nat.reduceAdd]
    rw [w1, e2]
  · rw [a96 16]
    simp only [Nat.reduceAdd]
    rw [w2, e9, ← hlo]
  · rw [a96 24]
    simp only [Nat.reduceAdd]
    rw [w3, h31, ← hhi]
  · rw [a96 32]
    simp only [Nat.reduceAdd]
    rw [w4, e9]
  · rw [a96 40]
    simp only [Nat.reduceAdd]
    rw [w5, h31]

/-- **The join**: the coefficients written, `add_round_poly` called. -/
theorem step3 (hp : Placed code k)
    (harp : Spec (Labels.label X86.Code.F.Add_round_poly_7884dce4.sym) Auto.ARP.PreV Auto.ARP.PostV)
    (hv : PreV m) {st : MachineState} (hA : AtC3 k m st) : Eventually stepX (fun st' => AtC4 k m st') st := by
  obtain ⟨J, hJ, g, hA⟩ := hA
  obtain ⟨h18, h31, hlo, hhi, hps, hself⟩ := hA.p
  refine hA.walk hp w3 (by walk_ret) ?_
  auto_leaves
    call (
      refine fun st1 hl => (At2H.callOJ hA hJ (allocWin hv) harp (σ0 := []) (res := []) (resM := [])
        (clim := [(0, 0, 8)]) ok34 rfl (K := stack + 648) (by omega) ?_ ?_ st1 hl).mono
        fun st2 ⟨J', hJ', h⟩ => ⟨J', hJ', _, h⟩
      · intro st1 hm hk hfoot hdf hrsp hK0 hWm hWn hWg
        have hfr := At2H.leafFr hA rfl hm (by decide +kernel)
        have hps1 := psLeaf2 hv hps hfr (hm.kept hA.wf)
        have hrsp' : rspOf st1.data = R 112 m := hrsp
        reg_of hm .rdi as hdi
        reg_of hm .rsi as hsi
        reg_of hm .rdx as hdx
        reg_of hm .rcx as hcx
        have e4 : g 4 = psOf m := Fixed.rsi (m0 := E0 m) hA.fixed
        have e17 : g 17 = rspOf m - BitVec.ofNat 64 112 := Fixed.frame (m0 := E0 m) hA.fixed
        have hb0 : (c3.envAt k g st.data).regions[0]? = some (g 17, 120) := by
          show (c3.regions g)[0]? = _
          rw [Cut.regions_get, show c3.rs[0]? = some (17, 120) by decide]
          rfl
        have hsi' : reg st1.data .rsi = R 96 m := by
          show st1.data.regs.get64 .rsi = _
          rw [hsi]
          show (Sym.ptr 0 ((16 : Nat) : Int)).eval _ = _
          rw [eval_ptr hb0, e17]
          unfold R
          bv_omega
        exact arpPre hv hps1.1 hrsp' hdf (hdi.trans e4) hsi' hdx hcx
      · intro st1 st2 hm hfoot hq
        have hfr := At2H.leafFr hA rfl hm (by decide +kernel)
        have hps1 := psLeaf2 hv hps hfr (hm.kept hA.wf)
        have hrsp0 := At2H.rsp_call hA hm (by decide +kernel : frameCall c3.toCut w3.S0 112 = true)
        have hrsp' : rspOf st1.data = R 112 m := hrsp0
        reg_of hm .rdi as hdi
        reg_of hm .rsi as hsi
        reg_of hm .rdx as hdx
        reg_of hm .rcx as hcx
        have e4 : g 4 = psOf m := Fixed.rsi (m0 := E0 m) hA.fixed
        have e17 : g 17 = rspOf m - BitVec.ofNat 64 112 := Fixed.frame (m0 := E0 m) hA.fixed
        have hb0 : (c3.envAt k g st.data).regions[0]? = some (g 17, 120) := by
          show (c3.regions g)[0]? = _
          rw [Cut.regions_get, show c3.rs[0]? = some (17, 120) by decide]
          rfl
        have hsi' : reg st1.data .rsi = R 96 m := by
          show st1.data.regs.get64 .rsi = _
          rw [hsi]
          show (Sym.ptr 0 ((16 : Nat) : Int)).eval _ = _
          rw [eval_ptr hb0, e17]
          unfold R
          bv_omega
        have hdi' : reg st1.data .rdi = psOf m := hdi.trans e4
        have hcf := cfLeaf hA hm (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) (by decide +kernel)
        obtain ⟨hps2, hself2, hB2⟩ := arpPost hv hps1.1 hrsp' hdi' hsi' hdx hcx hcf hq
        have hmov := arpMov hrsp' hdi' hv.sp hq
        have hJ' : ∀ a, InBlk st1.data.dmem (vS (psOf m)) 16 a ∨ (∃ c ∈ [(psOf m + BitVec.ofNat 64 24, 232)], In c a) →
            st1.data.dmem.get? a = none ∨ InOuter J a := fun a ha =>
          jOrR hv hA (by decide) (by decide) (by decide) rfl (c0 := (psOf m + BitVec.ofNat 64 24, 232))
            (wi_off hv.toClassic.pN (by decide) (by decide)) hfr hps1.1 ha
        have hmov' : VecMov st1.data.dmem st2.data.dmem (vS (psOf m)) 16
            ([(psOf m + BitVec.ofNat 64 24, 232)] ++ [(W 760 m, stack + 648)]) := hmov
        obtain ⟨h1, h2⟩ := VecMov.outer hmov' hJ'
        have hW := w648 hrsp' (hv.sp)
        refine ⟨h1.mono fun a h => ?_, hq.regs, h2, hq.df, ?_⟩
        · rcases h with h | h | h | h
          · refine .inr (.inl ?_)
            rw [← hW] at h
            exact h
          · exact .inr (.inr (.inl h))
          · exact .inr (.inr (.inr (.inl h)))
          · exact .inr (.inr (.inr (.inr h)))
        · have hnwB : NoWrap (R 96 m) 48 := by
            have g := geo hv
            have e3 : (R 96 m).toNat = (rspOf m).toNat - 96 := toNat_below (by have := g.h0; omega_only [this])
            unfold NoWrap
            have := g.w0
            have := g.h0
            omega_only [e3, this, ‹(rspOf m).toNat + 32 ≤ 2 ^ 64›]
          have hcf2 := Cf.keep hcf hB2 hnwB
          have hself3 : SameOn m.dmem st2.data.dmem (selfOf m, 40) := fun a ha =>
            (hself2 a ha).trans ((hps1.2 a ha).trans (hself a ha))
          auto_vcl [I4, h18, hps2, hcf2, hself3])

end

end

end X86.Auto.Rnd
