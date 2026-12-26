module

public import ProverAsm.Runtime.LibcWitness.Confine
public import ProverAsm.Runtime.LibcWitness.Pool
public import Bridge.ProverAsm.Statement.Runtime.Machine

/-!
# A dispatch site's wait on a host with one worker

`site_run`: a site that waits as `QuietWait` says, from a memory where no worker joined (`Pool::entry` and `Pool::exited` are `0`),
runs to the end of its wait. It changes only `Pool::entry`, which it closes.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

public section

/-- Two facts of one step are a fact of it. -/
theorem all_and {P Q : MachineState → Prop} {e : Effects} (h : e.All P) (h' : e.All Q) : e.All fun s => P s ∧ Q s := by
  induction e with
  | done a => exact ⟨h, h'⟩
  | undefined _ ih => exact fun v => ih v (h v) (h' v)
  | require_read_access _ _ ih => exact ih () h h'
  | require_write_access _ _ ih => exact ih () h h'
  | require_exec_access _ _ ih => exact ih () h h'
  | _ => exact h.elim

/-- `Pool::exited` is off `Pool::entry`. -/
theorem exited_off {p : BitVec 64} {i : Nat} (hi : i < 8) :
    ¬ InRange (p + BitVec.ofNat 64 poolEntry) 8 (p + BitVec.ofNat 64 poolExited + BitVec.ofNat 64 i) := by
  unfold InRange poolEntry poolExited
  bv_omega

variable [Host]

/-- **The site's wait ends**, with no worker joined. -/
theorem site_run (hall : Host.prog.all plain = true) {p : BitVec 64} {slot : BitVec 64 → Prop} {m : MachineData} {out : Int64}
    {J I : MachineState → Prop} (hq : QuietWait Host.exe p slot m J out I) {st0 : MachineState} (hI : I st0)
    (h0 : WordAt st0.data.dmem (p + BitVec.ofNat 64 poolEntry) 8 0) (hx : WordAt st0.data.dmem (p + BitVec.ofNat 64 poolExited) 8 0) :
    Eventually (step1 Host.exe) (fun st => st.pc = out ∧ I st ∧ Waited p 0 st.data.dmem ∧
      SameOutside st0.data.dmem st.data.dmem (InRange (p + BitVec.ofNat 64 poolEntry) 8)) st0 := by
  have hend := hq.ends st0 hI ⟨0, by unfold entryClosed; decide, hx, .inl h0⟩
  suffices key : ∀ st, Eventually (step1 Host.exe) (fun st' => st'.pc = out ∧ ∃ j, Waited p j st'.data.dmem) st → I st →
      (WordAt st.data.dmem (p + BitVec.ofNat 64 poolEntry) 8 0 ∨ WordAt st.data.dmem (p + BitVec.ofNat 64 poolEntry) 8 entryClosed) →
      WordAt st.data.dmem (p + BitVec.ofNat 64 poolExited) 8 0 →
      SameOutside st0.data.dmem st.data.dmem (InRange (p + BitVec.ofNat 64 poolEntry) 8) →
      Eventually (step1 Host.exe) (fun st => st.pc = out ∧ I st ∧ Waited p 0 st.data.dmem ∧
        SameOutside st0.data.dmem st.data.dmem (InRange (p + BitVec.ofNat 64 poolEntry) 8)) st from
    key st0 hend hI (.inl h0) hx fun _ _ => rfl
  intro st he
  have fin : ∀ s : MachineState, I s → WordAt s.data.dmem (p + BitVec.ofNat 64 poolExited) 8 0 →
      SameOutside st0.data.dmem s.data.dmem (InRange (p + BitVec.ofNat 64 poolEntry) 8) →
      (s.pc = out ∧ ∃ j, Waited p j s.data.dmem) → s.pc = out ∧ I s ∧ Waited p 0 s.data.dmem ∧
        SameOutside st0.data.dmem s.data.dmem (InRange (p + BitVec.ofNat 64 poolEntry) 8) := fun s hI hx hs ⟨hpc, j, hw⟩ => by
    obtain rfl : j = 0 := WordAt.eq hw.2 hx
    exact ⟨hpc, hI, hw, hs⟩
  induction he with
  | done s h => exact fun hI _ hx hs => .done _ (fin s hI hx hs h)
  | step s mid ht _ ih =>
    intro hI he hx hs
    rcases hq.quiet s hI with h | h | ⟨-, h⟩
    · exact .done _ (fin s hI hx hs h)
    · refine .step _ _ (all_and ht (step1In_frame hall h)) fun s' ⟨hm, hI', hf⟩ => ih s' hm hI' ?_ ?_ fun q hq' =>
        (hf.1 q id).trans (hs q hq')
      · exact he.imp (fun h => h.of_agree fun i _ => hf.1 _ id) fun h => h.of_agree fun i _ => hf.1 _ id
      · exact hx.of_agree fun i _ => hf.1 _ id
    refine .step _ _ (all_and ht (step1In_frame hall h)) fun s' ⟨hm, ⟨hI', hv⟩, hf⟩ => ih s' hm hI' ?_ ?_ fun q hq' =>
      (hf.1 q hq').trans (hs q hq')
    · rcases he with he | he
      · exact (hv 0 he).imp id And.right
      · exact (hv _ he).elim .inr fun h' => absurd h'.1 (Nat.lt_irrefl _)
    · exact hx.of_agree fun i hi => hf.1 _ (exited_off hi)

end

end ProverAsm.Runtime.LibcWitness
