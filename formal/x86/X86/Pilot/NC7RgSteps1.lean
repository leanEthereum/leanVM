module

public import X86.Pilot.NC7Steps6
public import X86.Pilot.NC7Steps2

/-!
# `New_call_7`'s steps around its `calloc`s, the entry and the exit, with the registry's effect

`NC7Steps2.entry`, `NC7Steps1.exit`, `NC7Steps5.t58`, `NC7Steps6.t74` again, each also stating the registry's
effect: the walks write only the frame, a `calloc` adds its block and keeps every other entry.
-/

namespace X86.Pilot.NC7Rg

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks X86.Pilot.NC7Inv1
  X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3 X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5
  X86.Pilot.NC7Steps6 X86.Pilot.NC7Facts1

@[expose] public section

variable [XHostV] [AllocModel]

/-- `free_step`, the block's entry gone. -/
theorem free_stepR {k i : Nat} {env : Env} {st : MachineState} {R : MachineState → Prop} {m : MachineData}
    {ws : List (Nat × BitVec 64)} (hpre : Pre m) (hcf : CallFrame m (G m) ws st.data) (hws : InFrame ws)
    (hpc : Stop.Ok env k st (.call "free" i)) (hspec : Spec (Labels.label "free") FreePre FreePost)
    (hsp : rspOf st.data = G m) {n : Nat} (hb : Blk m st.data.dmem (reg st.data .rdi) n) (hn : 0 < n)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = G m + 8#64 →
      CallFrame m (G m) ws st'.data →
      SameOutside st.data.dmem st'.data.dmem (fun q => InRange (reg st.data .rdi) n q ∨ AX st.data q) →
      live st'.data.dmem (reg st.data .rdi) = none →
      (∀ q, q ≠ reg st.data .rdi → live st'.data.dmem q = live st.data.dmem q) →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      Eventually (stepX) R st') : Eventually (stepX) R st :=
  call_leaf hpc hspec (freePre hpre hcf.kept hsp (hcf.df.trans hpre.df) hb hn) fun st' hpc' hsp' hq => by
    obtain ⟨-, hnone, hl, hfr, hso⟩ := hq.2 n hb.lv hb.ne
    have hf : SameOutside st.data.dmem st'.data.dmem (fun q => InRange (reg st.data .rdi) n q ∨ AX st.data q) :=
      hfr.mono fun q h => by
        rcases h with h | h | h
        · exact .inl h
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr h))
    have hX : ∀ p ∈ ws, ∀ j < 8,
        ¬(InRange (reg st.data .rdi) n (G m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) ∨
          AX st.data (G m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j)) := fun p hp j hj h => by
      rcases h with h | h
      · exact notIn_none hb.nw hb.fresh (ws_byte hpre (Kept.refl _) (hws p hp) hj).1 h
      · exact ws_ok hpre hcf.kept hsp hws p hp j hj h
    refine cont st' hpc' (by rw [hsp', hsp]) ⟨hcf.words.keep hf hX, hso.2.2.trans hcf.df, fun q hq0 => ?_⟩ hf hnone
      hl
      hso.1
    exact hso.2.1 q (notIn_none hb.nw hb.fresh hq0) (hcf.kept q hq0)

end

end X86.Pilot.NC7Rg
