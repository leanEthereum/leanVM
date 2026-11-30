module

public import X86.Cfg.SpecWNC10RowC

/-!
# `FillCtx::fill`'s pool task, every step's writes confined: a row from its steps

The pilot's row loops, `rowOk`, and the steps for the Rust model `rcv` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC10Row

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NC10Model X86.Pilot.NC10StageModel X86.Pilot.NC10RowModel
open X86.Pilot.NC10RowCuts

section
variable [AllocModel] [XHost]
variable {k : Nat} {cv : Cv} {BP : MachineData → Prop} (hs : StepsW k cv BP) {m : MachineData} (hpre : Pre m)
  (hbp : BP m) {t j : Nat} {c p : BitVec 64} {i : Nat}
include hs hpre hbp

/-- **The reads loop**, from read `e` to the tail. -/
theorem readsW {e : Nat} {st : MachineState} (h : At335 k cv m t j c p i e st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (At393 k cv m t j c p i) st :=
  Sym.loop (tr := wstepX Alloc.Reg (Wt m)) (Q := At393 k cv m t j c p i) (fun n st => ∃ e, At335 k cv m t j c p i e st ∧
      n = (readsT (tabOf m)).length - e)
    (fun _ st ⟨e, hE, hn⟩ => by
      by_cases hj : tabOf m = 4 ∧ e = 2
      · exact Eventually.monoWX (hs.jmp m hpre hbp t j c p i st (hj.2 ▸ hE) hj.1) fun _ h => .inl h
      · exact Eventually.monoWX (hs.s335 m hpre hbp t j c p i e st hE hj) fun _ h => h.elim
          (fun hE' => .inr ⟨(readsT (tabOf m)).length - (e + 1), by have := hE.elt; omega, e + 1, hE', rfl⟩) .inl)
    ⟨e, h, rfl⟩

/-- **The counts loop and the dispatch**, from count `q` to the tail. -/
theorem countsW {q : Nat} {st : MachineState} (h : At208 k cv m t j c p i q st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (At393 k cv m t j c p i) st := by
  refine Eventually.bindWX (Sym.loop (tr := wstepX Alloc.Reg (Wt m)) (Q := At217 k cv m t j c p i)
    (fun n st => ∃ q, At208 k cv m t j c p i q st ∧ n = cntN (tabOf m) - q)
    (fun _ st ⟨q, hQ, hn⟩ => Eventually.monoWX (hs.s208 m hpre hbp t j c p i q st hQ) fun _ h => h.elim
      (fun hQ' => .inr ⟨cntN (tabOf m) - (q + 1), by have := hQ.qlt; omega, q + 1, hQ', rfl⟩) .inl)
    ⟨q, h, rfl⟩) fun st1 h1 => ?_
  by_cases h5 : tabOf m = 5
  · exact hs.kec m hpre hbp t j c p i st1 h1 h5
  · exact Eventually.bindWX (hs.s217 m hpre hbp t j c p i st1 h1 h5) fun st2 h2 =>
      h2.elim (fun h => .done _ h) fun h => readsW hs hpre hbp h

/-- **A trace row**, from operand `n` to the tail. -/
theorem operandsW {n : Nat} {st : MachineState} (h : At170 k cv m t j c p i n st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (At393 k cv m t j c p i) st :=
  Eventually.bindWX (Sym.loop (tr := wstepX Alloc.Reg (Wt m)) (Q := At208 k cv m t j c p i 0)
    (fun x st => ∃ n, At170 k cv m t j c p i n st ∧ x = tget opEndT (tabOf m) - 2 - n)
    (fun _ st ⟨n, hN, hx⟩ => Eventually.monoWX (hs.s170 m hpre hbp t j c p i n st hN) fun _ h => h.elim
      (fun hN' => .inr ⟨tget opEndT (tabOf m) - 2 - (n + 1), by have := hN.nlt; omega, n + 1, hN', rfl⟩) .inl)
    ⟨n, h, rfl⟩) fun _ h1 => countsW hs hpre hbp h1

end

end X86.Pilot.NC10Row

namespace X86.Pilot.NC10Row

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NC10Model X86.Pilot.NC10StageModel X86.Pilot.NC10RowModel
open X86.Pilot.NC10RowCuts

section
variable [AllocModel] [XHost]

/-- **One row from its steps.** -/
theorem rowOkW {k : Nat} {cv : Cv} {BP : MachineData → Prop} (hs : StepsW k cv BP) : RowOkW k cv BP :=
  fun m hpre hbp t j c p i st h => by
    have tail : ∀ st', At393 k cv m t j c p i st' →
        Eventually (wstepX Alloc.Reg (Wt m)) (fun st'' => At116 k cv m t j c p (i + 1) st'' ∨ At404 k cv m t j c p
            st'') st' :=
      fun st' h' => hs.s393 m hpre hbp t j c p i st' h'
    by_cases hr : rowOf t j i < nRows m
    · exact Eventually.bindWX (hs.row m hpre hbp t j c p i st h hr) fun _ h1 =>
        Eventually.bindWX (operandsW hs hpre hbp h1) tail
    · exact Eventually.bindWX (hs.pad m hpre hbp t j c p i st h (by omega)) tail

end

end X86.Pilot.NC10Row

namespace X86.Pilot.NC10RowSteps

open X86.Sym X86.Alloc X86.AllocModel X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts X86.Pilot.NC10RowPre X86.Pilot.NC10RowTab

section
variable [AllocModel] [XHost]

theorem tail393W {k : Nat} (hp : Placed code k) {cv : Cv} {BP : MachineData → Prop} (hc : ∀ m, BP m → BPc m) :
    Tail393W k cv BP := fun m hpre hbp _ _ _ _ _ _ h => NC10RowTail.s393W hp hpre (hc m hbp) h

theorem cnt208W {k : Nat} (hp : Placed code k) {BP : MachineData → Prop} (hc : ∀ m, BP m → BPc m)
    (hr : ∀ m, BP m → BPr m) : Cnt208W k rcv BP := fun m hpre hbp _ _ _ _ _ _ _ h =>
  NC10RowCnt.s208W hp hpre (hc m hbp) (hr m hbp) h

theorem pad116W {k : Nat} (hp : Placed code k) (hmc : SpecWX Alloc.Reg (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt
    Memcpy.Post) :
    Pad116W k rcv BP := fun _ hpre hbp _ _ _ _ _ _ h hR =>
  Eventually.bindWX (NC10RowHead.s116W hp hpre hbp.1 hbp.2.1 h) fun _ h1 => h1.elim
    (fun h1 => NC10RowPad.s283W hp hmc hpre hbp.1 hbp.2.1 hbp.2.2.2 h1.1 hR) fun h1 => absurd hR (Nat.not_le.mpr h1.2)

theorem row116W {k : Nat} (hp : Placed code k) : Row116W k rcv BP := fun _ hpre hbp _ _ _ _ _ _ h hR =>
  Eventually.bindWX (NC10RowHead.s116W hp hpre hbp.1 hbp.2.1 h) fun _ h1 => h1.elim
    (fun h1 => absurd h1.2 (Nat.not_le.mpr hR)) fun h1 =>
      Eventually.bindWX (NC10RowTrace.s129W hp hpre hbp.1 hbp.2.1 hbp.2.2.1 h1.1 h1.2) fun _ h2 =>
        NC10RowTrace.s157W hp hpre hbp.1 hbp.2.1 hbp.2.2.1 h2

theorem op170W {k : Nat} (hp : Placed code k) : Op170W k rcv BP := fun _ hpre hbp _ _ _ _ _ _ _ h =>
  NC10RowOp.s170W hp hpre hbp.1 hbp.2.1 hbp.2.2.1 h

end

end X86.Pilot.NC10RowSteps

namespace X86.Pilot.NC10RowFin

open X86.Sym X86.Alloc X86.AllocModel X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts X86.Pilot.NC10RowPre X86.Pilot.NC10RowTab X86.Pilot.NC10RowSteps
open X86.Pilot.NC10RowDisp X86.Pilot.NC10RowRd X86.Pilot.NC10RowRd1 X86.Pilot.NC10RowRd3 X86.Pilot.NC10RowJmp
open X86.Pilot.NC10RowJmp2 X86.Pilot.NC10RowKec X86.Pilot.NC10RowKec1 X86.Pilot.NC10RowKec2 X86.Pilot.NC10RowKec3

section
variable [AllocModel] [XHost]

theorem disp217W {k : Nat} (hp : Placed code k) : Disp217W k rcv BP := fun _ hpre hbp _ _ _ _ _ _ h h5 =>
  Eventually.monoWX (s217W hpre hbp.1 hbp.2.1 h hp) fun _ h' => h'.elim (fun h' => .inl h'.2) fun h' =>
    h'.elim .inr fun h' => absurd h'.tab h5

theorem kec217W {k : Nat} (hp : Placed code k) (hmc : SpecWX Alloc.Reg (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt
    Memcpy.Post) :
    Kec217W k rcv BP := fun m hpre hbp t j c p i _ h h5 =>
  Eventually.bindWX (s217W hpre hbp.1 hbp.2.1 h hp) fun _ h1 => by
    rcases h1 with h1 | h1 | h1
    · exact absurd (h1.1.symm.trans h5) (by decide)
    · exact absurd h5 (by have := h1.tab.1; omega)
    · have tail : ∀ st, At264 k m t j c p i st → Eventually (wstepX Alloc.Reg (Wt m)) (At393 k rcv m t j c p i) st :=
        fun _ h4 =>
        Eventually.bindWX (k264W hp hpre hbp.1 hbp.2.1 hbp.2.2.1 h4) fun _ h5 =>
          k272W hp hmc hpre hbp.1 hbp.2.1 hbp.2.2.2 h5
      exact Eventually.bindWX (k232W hpre hbp.1 hbp.2.1 hbp.2.2.1 h1 hp) fun _ h2 =>
        Eventually.bindWX (k248W hpre hbp.1 hbp.2.1 h2 hp) fun _ h3 => h3.elim (tail _) fun h3 =>
          Eventually.bindWX (k255W hp hpre hbp.1 hbp.2.1 h3) fun _ h4 => tail _ h4

theorem rd335W {k : Nat} (hp : Placed code k) : Rd335W k rcv BP := fun _ hpre hbp _ _ _ _ _ _ _ h hj =>
  Eventually.bindWX (s335W hpre hbp.1 hbp.2.1 hbp.2.2.1 h hp) fun _ h1 => h1.elim
    (fun h1 => Eventually.bindWX (s348W hpre hbp.1 hbp.2.1 h1 hp) fun _ h2 =>
      s357W hpre hbp.1 hbp.2.1 hbp.2.2.1 h2 hp hj)
    fun h1 => s357W hpre hbp.1 hbp.2.1 hbp.2.2.1 h1 hp hj

theorem jmp335W {k : Nat} (hp : Placed code k) (hinv : SpecWX Alloc.Reg (Labels.label invL) F64Inv.Pre F64Inv.Wt
    F64Inv.Post) :
    Jmp335W k rcv BP := fun m hpre hbp t j c p i _ h h4 =>
  have last : ∀ st, At357 k rcv m t j c p i 2 st → Eventually (wstepX Alloc.Reg (Wt m)) (At393 k rcv m t j c p i) st :=
      fun _ h2 =>
    Eventually.bindWX (jcallW hpre hbp.1 hbp.2.1 hbp.2.2.1 h2 h4 hp hinv) fun _ h3 => s380W hp hpre hbp.1 hbp.2.1 h3
  Eventually.bindWX (s335W hpre hbp.1 hbp.2.1 hbp.2.2.1 h hp) fun _ h1 => h1.elim
    (fun h1 => Eventually.bindWX (s348W hpre hbp.1 hbp.2.1 h1 hp) fun _ h2 => last _ h2) (last _)

end

end X86.Pilot.NC10RowFin

end
