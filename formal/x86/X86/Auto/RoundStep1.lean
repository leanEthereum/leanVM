module

public import X86.Auto.RoundStep0

/-!
# `Sumcheck::round`: back from `inv`, the call to `field::mul`
-/

namespace X86.Auto.Rnd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit
  X86.Pilot.ProverTr X86.Auto.V X86.Code.F.Round_2cec2052
open X86.Pilot.Round (selfOf psOf oneP t0 t1 t2 ch0 ch1 nv sent gF someOf z0 z1 o0 o1 i0 i1 v0 v1 invR prodN c1lo c1hi)
open X86.Pilot.KeccakF (rcL rcBytes tbl)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- Back from `mul` (cut 2): `mul(value + zero, r.inv())` in RAX:RDX. -/
def I2 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 18 = rspOf m + BitVec.ofNat 64 8 ∧ someOf m = false ∧ g 22 = (prodN m).extractLsb' 0 64 ∧
    g 23 = (prodN m).extractLsb' 64 64 ∧ Ps m (t0 m) [] d.dmem ∧ SameOn m.dmem d.dmem (selfOf m, 40)

def AtC2 (k : Nat) (m : MachineData) (st : MachineState) : Prop :=
  ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 112 (OA m ++ J) c2 (I2 m) g st

/-- **`field::mul`'s precondition** at a call with RSP at `R 112`. -/
theorem mulPre (hv : PreV m) {t : T} {ds : List (List (BitVec 64))} {d : MachineData} (h : Ps m t ds d.dmem)
    (hsp : rspOf d = R 112 m) (hWm : Mapped d.dmem (rspOf d) 8) (hWn : NoWrap (rspOf d) 8) : FieldMul.Pre d := by
  have hc := hv.toClassic
  have g := geo hv
  have h0 := g.h0
  have hW := g.hW
  have e1 : (R 112 m).toNat = (rspOf m).toNat - 112 := toNat_below (by omega_only [h0])
  obtain ⟨hmap, -⟩ := fmKeepV hv h
  refine ⟨hmap, hc.fmN, hv.fmA, hWm, hWn, ?_⟩
  have := hc.fmW
  unfold Apart at this ⊢
  rw [hsp]
  omega_only [this, e1, hW, h0]

/-- **Back from `inv`**: the call to `field::mul`. -/
theorem step1 (hp : Placed code k)
    (hmul : Spec (Labels.label X86.Code.F.Field_mul_34eb0621.sym) FieldMul.Pre FieldMul.Post) (hv : PreV m)
    {st : MachineState} (hA : AtC1 k m st) : Eventually stepX (fun st' => AtC2 k m st') st := by
  obtain ⟨J, hJ, g, hA⟩ := hA
  obtain ⟨h18, hs, h20, h21, h28, h29, hps, hself⟩ := hA.p
  refine hA.walk hp w1 (by walk_ret) ?_
  auto_leaves
    call (
      refine fun st1 hl => (At2H.callOJ hA hJ (allocWin hv) hmul (σ0 := []) (res := [(.rax, 22), (.rdx, 23)])
        (resM := []) (clim := [(0, 0, 8)]) ok12 rfl (K := 0) (by omega) ?_ ?_ st1 hl).mono
        fun st2 ⟨J', hJ', h⟩ => ⟨J', hJ', _, h⟩
      · intro st1 hm hk hfoot hdf hrsp hK0 hWm hWn hWg
        have hfr := At2H.leafFr hA rfl hm (by decide +kernel)
        have hps1 := psLeaf2 hv hps hfr (hm.kept hA.wf)
        have hrsp' : rspOf st1.data = R 112 m := hrsp
        exact mulPre hv hps1.1 hrsp' (by simpa using hWm) (by simpa using hWn)
      · intro st1 st2 hm hfoot hq
        have hfr := At2H.leafFr hA rfl hm (by decide +kernel)
        have hps1 := psLeaf2 hv hps hfr (hm.kept hA.wf)
        refine ⟨fun a _ => by rw [hq.2.2.1], hq.2.2.2.1, fun q _ h => hq.2.2.2.2.1 q h, hq.2.2.2.2.2, ?_⟩
        have hd : st2.data.dmem = st1.data.dmem := hq.2.2.1
        have hPs : Ps m (t0 m) [] st2.data.dmem := by rw [hd]; exact hps1.1
        have hself' : SameOn m.dmem st2.data.dmem (selfOf m, 40) := by
          rw [hd]
          exact fun a ha => (hps1.2 a ha).trans (hself a ha)
        reg_of hm .rdi as hdi
        reg_of hm .rsi as hsi
        reg_of hm .rdx as hdx
        reg_of hm .rcx as hcx
        have hprod : FieldMul.prod st1.data = prodN m := by
          unfold FieldMul.prod prodN FieldMul.a FieldMul.b
          have hf : word128 st1.data.dmem FieldMul.tableAddr = gF m := (fmKeepV hv hps1.1).2.trans hv.fmV.symm
          simp only [reg] at *
          rw [hf, hdi, hsi, hdx, hcx]
          simp only [h20, h21, h28, h29]
        auto_vcl [I2, h18, hs, hPs, hself']
        · have := hq.1
          rw [hprod] at this
          exact this
        · have := hq.2.1
          rw [hprod] at this
          exact this)

end

end

end X86.Auto.Rnd
