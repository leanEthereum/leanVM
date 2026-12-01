module

public import X86.Cfg.ConcLiftD
public import X86.Cfg.SpecWKit

/-!
# Contracts whose steps name stores only in their write set

`Conc.TaskSpecsS` asks of a task that every step's instruction name as stored to (`Conc.storesOf`) only bytes it may
write: the discipline of the TSO reduction counts a store of a byte's own value as a write. `wstep W` says it of
every step already (the walks' leaves bound the stores, `stepD_okW`), so `wstepS` is `wstep`, `SpecWS` is `SpecW`
(`SpecW.specWS`, `SpecWS.specW`), and the lemmas here are `SpecW`'s under the names the concurrent lift uses.
-/

namespace X86

open Sym

@[expose] public section

variable [XHostV]

/-- Kraken's step, its writes in `W`, and every byte its instruction names as stored to in `W`: `wstep`. -/
def wstepS (W : BitVec 64 → Prop) (s : MachineState) (P : MachineState → Prop) : Prop :=
  wstep W s P

/-- **A contract whose every step names stores and writes only in `W m`.** -/
def SpecWS (entry : Int64) (P : MachineData → Prop) (W : MachineData → BitVec 64 → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (wstepS (W m))
    (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ⟨m, entry⟩

theorem wstepS_mono {W W' : BitVec 64 → Prop} (hW : ∀ p, W p → W' p) {s : MachineState} {P : MachineState → Prop}
    (h : wstepS W s P) : wstepS W' s P :=
  wstep_mono hW h

theorem eventually_wstepS_mono {W W' : BitVec 64 → Prop} (hW : ∀ p, W p → W' p) {post : MachineState → Prop}
    {s : MachineState} (h : Eventually (wstepS W) post s) : Eventually (wstepS W') post s :=
  eventually_wstep_mono hW h

theorem eventually_wstep_of_wstepS {W : BitVec 64 → Prop} {post : MachineState → Prop} {s : MachineState}
    (h : Eventually (wstepS W) post s) : Eventually (wstep W) post s :=
  h

theorem Eventually.bindWS {W : BitVec 64 → Prop} {p q : MachineState → Prop} {s : MachineState}
    (h : Eventually (wstepS W) p s) (k : ∀ s', p s' → Eventually (wstepS W) q s') : Eventually (wstepS W) q s :=
  eventually_trans _ p q s h k

theorem Eventually.monoWS {W : BitVec 64 → Prop} {p q : MachineState → Prop} {s : MachineState}
    (h : Eventually (wstepS W) p s) (k : ∀ s', p s' → q s') : Eventually (wstepS W) q s :=
  eventually_weaken _ p q s k h

/-- A run naming stores in `W` ends equal to its start outside `W`. -/
theorem wstepS_sameOutside {W : BitVec 64 → Prop} {post : MachineState → Prop} {s : MachineState}
    (h : Eventually (wstepS W) post s) :
    Eventually (wstepS W) (fun st ↦ post st ∧ SameOutside s.data.dmem st.data.dmem W) s :=
  wstep_sameOutside h

section
variable {entry : Int64} {P : MachineData → Prop} {W : MachineData → BitVec 64 → Prop}
  {Q : MachineData → MachineData → Prop}

/-- **A confined contract names its stores in its write set.** -/
theorem SpecW.specWS (h : SpecW entry P W Q) : SpecWS entry P W Q := h

theorem SpecWS.specW (h : SpecWS entry P W Q) : SpecW entry P W Q := h

theorem SpecWS.frame (h : SpecWS entry P W Q) :
    SpecWS entry P W fun m m' ↦ Q m m' ∧ SameOutside m.dmem m'.dmem (W m) :=
  SpecW.frame h

theorem SpecWS.mono (h : SpecWS entry P W Q) {P' : MachineData → Prop} {W' : MachineData → BitVec 64 → Prop}
    {Q' : MachineData → MachineData → Prop} (hP : ∀ m, P' m → P m) (hW : ∀ m p, W m p → W' m p)
    (hQ : ∀ m m', P' m → Q m m' → Q' m m') : SpecWS entry P' W' Q' :=
  SpecW.mono h hP hW hQ

theorem SpecWS.apply (h : SpecWS entry P W Q) {s : MachineState} (hpc : s.pc = entry) (hP : P s.data) :
    Eventually (wstepS (W s.data))
      (fun st ↦ st.pc = retOf s.data ∧ rspOf st.data = rspOf s.data + 8#64 ∧ Q s.data st.data) s :=
  SpecW.apply h hpc hP

theorem SpecWS.at_entry {F : List Directive} {k : Nat} {l : Label} (hp : Placed F k) (he : F[0]? = some (.label l))
    (h : SpecWS (Host.addrOf k) P W Q) : SpecWS (Labels.label l) P W Q :=
  SpecW.at_entry hp he h

end

/-- **A call leaf of a contract naming stores in its window**, which the caller's `W` holds. -/
theorem call_leafWS {env : Sym.Env} {k : Nat} {l : Label} {i : Nat} {st : MachineState} {P : MachineData → Prop}
    {Wc : MachineData → BitVec 64 → Prop} {Q : MachineData → MachineData → Prop} {W : BitVec 64 → Prop}
    {R : MachineState → Prop} (hpc : Sym.Stop.Ok env k st (.call l i)) (hspec : SpecWS (Labels.label l) P Wc Q)
    (hP : P st.data) (hW : ∀ p, Wc st.data p → W p)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = rspOf st.data + 8#64 → Q st.data st'.data →
      Eventually (wstepS W) R st') :
    Eventually (wstepS W) R st :=
  call_leafW hpc hspec hP hW cont

namespace Sym

/-- `div_okW` naming no store. -/
theorem div_okWS {env : Env} {k : Nat} {p : Program} {w : Width} (hw : (w == .W8) = false) {r : Reg64}
    (hdp : (divD w r :: p).IsInfixAt Host.prog k) {S S' : SState} {m : MachineData} (hwf : env.WF)
    (hm : Match env S m) (h : divState w r S = some S') (hdx : (m.regs.get (.low .rdx w)).toNat = 0)
    (hb : (m.regs.get (.low r w)).toNat ≠ 0) {W : BitVec 64 → Prop} (hS : ∀ a, Written env S a → W a) :
    Eventually (wstepS W) (fun st => Match env S' st.data ∧ st.pc = Host.addrOf (k + 1)) ⟨m, Host.addrOf k⟩ :=
  div_okW hw hdp hwf hm h hdx hb hS

section
variable {env : Env} {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat}
  {W : BitVec 64 → Prop}

/-- **One directive, its step naming stores and writing in `W`**: `stepD_okW`. -/
theorem stepD_okWS {d : Directive} {p : Program} (hdp : (d :: p).IsInfixAt Host.prog k) {S S' : SState} {x : Exit}
    {m : MachineData} (hwf : env.WF) (hm : Match env S m) (h : stepD d S = some (S', x))
    (hret : ∀ l, x = .call l → env.ret = (Host.addrOf k.succ).toBitVec) (hS : ∀ a, Written env S a → W a)
    (hS' : ∀ a, Written env S' a → W a) :
    Eventually (wstepS W) (fun st => Match env S' st.data ∧ PcOk env x (Host.addrOf k.succ) st)
      ⟨m, Host.addrOf k⟩ :=
  stepD_okW hdp hwf hm h hret hS hS'

/-- **A walk run from a machine state, its steps naming stores in `W`**: `walk_thenW`. -/
theorem walk_thenWS (hp : Placed code k) {i : Nat} {S : SState} {lv : List Leaf} (hw : run code jt cuts i S = some lv)
    (hwf : env.WF) (hret : AllOf (fun lf => lf.stop.RetOk env k) lv)
    (hcov : AllOf (fun lf => ∀ a, Written env lf.S a → W a) lv) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds env k st' → Eventually (wstepS W) R st') lv) :
    Eventually (wstepS W) R st :=
  walk_thenW hp hw hwf hret hcov hpc hm cont

/-- `walk_casesW`, its steps naming stores in `W`. -/
theorem walk_casesWS (hp : Placed code k) {i : Nat} {S : SState} {lv : List Leaf}
    (hw : run code jt cuts i S = some lv) (hwf : env.WF) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k)
    (hcov : CovL env W lv) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data)
    {R : MachineState → Prop} (cont : ∀ lf ∈ lv, ∀ st', lf.Holds env k st' → Eventually (wstepS W) R st') :
    Eventually (wstepS W) R st :=
  walk_casesW hp hw hwf hret hcov hpc hm cont

end

end Sym

end

end X86
