module

public import X86.Cfg.SpecWNC7Kit2
public import X86.Cfg.SpecWNC7Walks
public import X86.Cfg.SpecWAlong
public import X86.Pilot.NC7Steps3
public import X86.Cfg.SpecWNC7Steps1
public import X86.Cfg.SpecWNC7Steps2

/-!
# The Keccak permutation's pool task, every step's writes confined: `NC7Steps3`

`calloc_step`, `free_step` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC7Steps3

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NC7Inv1 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2
open X86.Cfg

section
variable [AllocModel] [XHostV]

/-- **A call to `calloc`** with a nonnull result, RSP at the frame's base: the frame's words kept. -/
theorem calloc_stepW {k i : Nat} {env : Env} {st : MachineState} {R : MachineState → Prop} {m : MachineData}
    {ws : List (Nat × BitVec 64)} (hpre : Pre m) (hcf : CallFrame m (G m) ws st.data) (hws : InFrame ws)
    (hpc : Stop.Ok env k st (.call "calloc" i))
    (hspec : SpecWX Alloc.Reg (Labels.label "calloc") CallocPre Alloc.Win (MallocKit.NonNull CallocPost)) (hsp :
        rspOf st.data = G m)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = G m + 8#64 →
      MallocKit.NonNull CallocPost st.data st'.data → CallFrame m (G m) ws st'.data →
      SameOutside st.data.dmem st'.data.dmem (AX st.data) →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      Eventually (wstepX Alloc.Reg (Wt m)) R st') : Eventually (wstepX Alloc.Reg (Wt m)) R st := by
  have hQ : ∀ d', MallocKit.NonNull CallocPost st.data d' →
      SameOutside st.data.dmem d'.dmem (AX st.data) ∧ Saved st.data d' := fun d' hq => by
    obtain ⟨_, hF, -, -, -, hfr⟩ := hq.1.2.1 hq.2
    refine ⟨hfr.mono fun q h => ?_, hq.1.2.2⟩
    rcases h with h | h | h
    · rcases hs : st.data.dmem.get? q with _ | x
      · exact .inl hs
      · exact absurd h (notIn_none hF.1 hF.2.1 (by rw [hs]; rfl))
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  exact CallFrame.stepWX hcf hpc hspec (callocPre hpre hcf.kept hsp (hcf.df.trans hpre.df)) (winWt7 hpre hsp) hQ
    (ws_ok hpre hcf.kept hsp hws) fun st' h1 h2 h3 h4 h5 => cont st' h1 (by rw [h2, hsp]) h3 h4 (hQ _ h3).1 h5

/-- **A call to `free`** of a block allocated since the entry, RSP at the frame's base: the frame's words kept. -/
theorem free_stepW {k i : Nat} {env : Env} {st : MachineState} {R : MachineState → Prop} {m : MachineData}
    {ws : List (Nat × BitVec 64)} (hpre : Pre m) (hcf : CallFrame m (G m) ws st.data) (hws : InFrame ws)
    (hpc : Stop.Ok env k st (.call "free" i)) (hspec : SpecWX Alloc.Reg (Labels.label "free") FreePre
        Alloc.OldWin FreePost)
    (hsp : rspOf st.data = G m) {n : Nat} (hb : Blk m st.data.dmem (reg st.data .rdi) n) (hn : 0 < n)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = G m + 8#64 →
      CallFrame m (G m) ws st'.data →
      SameOutside st.data.dmem st'.data.dmem (fun q => InRange (reg st.data .rdi) n q ∨ AX st.data q) →
      (∀ q, q ≠ reg st.data .rdi → live st'.data.dmem q = live st.data.dmem q) →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      Eventually (wstepX Alloc.Reg (Wt m)) R st') : Eventually (wstepX Alloc.Reg (Wt m)) R st :=
  call_leafWX hpc hspec (freePre hpre hcf.kept hsp (hcf.df.trans hpre.df) hb hn) (freeWin7 hpre hsp hb) fun st'
      hpc' hsp' hq => by
    obtain ⟨-, -, hl, hfr, hso⟩ := hq.2 n hb.lv hb.ne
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
    refine cont st' hpc' (by rw [hsp', hsp]) ⟨hcf.words.keep hf hX, hso.2.2.trans hcf.df, fun q hq0 => ?_⟩ hf hl
      hso.1
    exact hso.2.1 q (notIn_none hb.nw hb.fresh hq0) (hcf.kept q hq0)

end

end X86.Pilot.NC7Steps3

end
