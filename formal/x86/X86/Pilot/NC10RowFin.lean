module

public import X86.Pilot.NC10RowSteps
public import X86.Pilot.NC10RowKec3

/-!
# `New_call_10`'s row: the dispatch's, `KECCAK`'s and the reads' steps

`Disp217`, `Kec217` (given `memcpy`), `Rd335` and `Jmp335` (given `F64::inv`) for the Rust model `rcv`, given `BP`.
-/

namespace X86.Pilot.NC10RowFin

open X86.Sym X86.Alloc X86.AllocModel X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts X86.Pilot.NC10RowPre X86.Pilot.NC10RowTab X86.Pilot.NC10RowSteps
open X86.Pilot.NC10RowDisp X86.Pilot.NC10RowRd X86.Pilot.NC10RowRd1 X86.Pilot.NC10RowRd3 X86.Pilot.NC10RowJmp
open X86.Pilot.NC10RowJmp2 X86.Pilot.NC10RowKec X86.Pilot.NC10RowKec1 X86.Pilot.NC10RowKec2 X86.Pilot.NC10RowKec3

@[expose] public section

variable [AllocModel] [XHost]

theorem disp217 {k : Nat} (hp : Placed code k) : Disp217 k rcv BP := fun _ hpre hbp _ _ _ _ _ _ h h5 =>
  Eventually.mono (s217 hpre hbp.1 hbp.2.1 h hp) fun _ h' => h'.elim (fun h' => .inl h'.2) fun h' =>
    h'.elim .inr fun h' => absurd h'.tab h5

theorem kec217 {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) :
    Kec217 k rcv BP := fun m hpre hbp t j c p i _ h h5 =>
  Eventually.bind (s217 hpre hbp.1 hbp.2.1 h hp) fun _ h1 => by
    rcases h1 with h1 | h1 | h1
    · exact absurd (h1.1.symm.trans h5) (by decide)
    · exact absurd h5 (by have := h1.tab.1; omega)
    · have tail : ∀ st, At264 k m t j c p i st → Eventually (stepX) (At393 k rcv m t j c p i) st := fun _ h4 =>
        Eventually.bind (k264 hp hpre hbp.1 hbp.2.1 hbp.2.2.1 h4) fun _ h5 =>
          k272 hp hmc hpre hbp.1 hbp.2.1 hbp.2.2.2 h5
      exact Eventually.bind (k232 hpre hbp.1 hbp.2.1 hbp.2.2.1 h1 hp) fun _ h2 =>
        Eventually.bind (k248 hpre hbp.1 hbp.2.1 h2 hp) fun _ h3 => h3.elim (tail _) fun h3 =>
          Eventually.bind (k255 hp hpre hbp.1 hbp.2.1 h3) fun _ h4 => tail _ h4

theorem rd335 {k : Nat} (hp : Placed code k) : Rd335 k rcv BP := fun _ hpre hbp _ _ _ _ _ _ _ h hj =>
  Eventually.bind (s335 hpre hbp.1 hbp.2.1 hbp.2.2.1 h hp) fun _ h1 => h1.elim
    (fun h1 => Eventually.bind (s348 hpre hbp.1 hbp.2.1 h1 hp) fun _ h2 =>
      s357 hpre hbp.1 hbp.2.1 hbp.2.2.1 h2 hp hj)
    fun h1 => s357 hpre hbp.1 hbp.2.1 hbp.2.2.1 h1 hp hj

theorem jmp335 {k : Nat} (hp : Placed code k) (hinv : Spec (Labels.label invL) F64Inv.Pre F64Inv.Post) :
    Jmp335 k rcv BP := fun m hpre hbp t j c p i _ h h4 =>
  have last : ∀ st, At357 k rcv m t j c p i 2 st → Eventually (stepX) (At393 k rcv m t j c p i) st := fun _ h2 =>
    Eventually.bind (jcall hpre hbp.1 hbp.2.1 hbp.2.2.1 h2 h4 hp hinv) fun _ h3 => s380 hp hpre hbp.1 hbp.2.1 h3
  Eventually.bind (s335 hpre hbp.1 hbp.2.1 hbp.2.2.1 h hp) fun _ h1 => h1.elim
    (fun h1 => Eventually.bind (s348 hpre hbp.1 hbp.2.1 h1 hp) fun _ h2 => last _ h2) (last _)

end

end X86.Pilot.NC10RowFin
