module

public import ProverX64V3Clmul.Shim.ProveExec.CallEdge
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
import ProverAsm.Heavy

/-!
# Three calls of the C library from `cpu::prove_execution` (x86-64)

On a host that places the pinned code of `cpu::prove_execution`, one machine step from the call instruction reaches the callee's entry, and the callee's
contract gives the return to the next directive:

- `powers_alloc`: `malloc`, directive 186, the first allocation of the table of powers;
- `build_copy`: `memcpy`, directive 2631, after the build;
- `page_free`: `free` through R12, directive 2642, in the loop that frees the memory's pages.

The state at the call instruction is a hypothesis: its registers, its stack, and where the blocks lie. So are the three contracts. No theorem here says that a
run of `cpu::prove_execution` reaches one of these calls in such a state.
-/

namespace ProverX64V3Clmul.Shim.ProveExec

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Shim.Drop (apart_of_off)

public section

/-- `cpu::prove_execution`'s code. -/
abbrev peCode : List Directive := ProverX64V3Clmul.Prove.CpuProveExecution.code

theorem malloc_ok : callOk peCode 186 (gotS "malloc@GOTPCREL" "malloc") "malloc" = true := by decide +kernel
theorem memcpy_ok : callOk peCode 2631 (gotS "memcpy@GOTPCREL" "memcpy") "memcpy" = true := by decide +kernel
theorem free_ok : callOk peCode 2642 (regS .r12 "free") "free" = true := by decide +kernel

section
variable [Host] {k S : Nat} {rt : Runtime} {σ : RtState} {st : MachineState}

/-- **The first allocation of the table of powers** (`malloc`, 186), of `n` bytes, RDI. -/
theorem powers_alloc (hp : NativeRustcX64.Placed peCode k) (hpc : st.pc = Host.addrOf (k + 186)) (hrt : RtPre rt (S + 8) σ st.data)
    (hdf : st.data.df = false) (hn : 0 < (reg st.data .rdi).toNat) (hspec : MallocSpec rt S) :
    step1 Host.exe st (fun callee =>
      Edge k 186 "malloc" st.data callee ∧ RtPre rt S σ callee.data ∧ reg callee.data .rdi = reg st.data .rdi ∧
      Eventually (step1 Host.exe) (fun st' =>
        st'.pc = Host.addrOf (k + 187) ∧ rspOf st'.data = rspOf st.data ∧ st'.data.df = false ∧
        ∃ σ', Allocated rt S σ σ' callee.data st'.data (reg st'.data .rax) (reg st.data .rdi).toNat
          (MallocAligned (reg st.data .rdi).toNat)) callee) := by
  refine step1_mono (got_edge (l := "malloc") hp (by decide) (by decide +kernel) malloc_ok hrt hpc) fun c e => ?_
  have hc : reg c.data .rdi = reg st.data .rdi := e.args .rdi (by simp)
  refine ⟨e, e.rtPre hrt, hc, ?_⟩
  refine (e.ret_of (hspec σ) ⟨e.rtPre hrt, by rw [hc]; exact hn, e.df.trans hdf⟩).mono fun s ⟨h1, h2, ⟨σ', h3⟩, h4⟩ =>
    ⟨h1, h2, h4, σ', ?_⟩
  rwa [hc] at h3

/-- **The copy after the build** (`memcpy`, 2631), of at least one byte. -/
theorem build_copy (hp : NativeRustcX64.Placed peCode k) (hpc : st.pc = Host.addrOf (k + 2631))
    (hrt : RtPre rt (S + 8) σ st.data) (hdf : st.data.df = false) (hn : 0 < (reg st.data .rdx).toNat)
    (hmd : Mapped st.data.dmem (reg st.data .rdi) (reg st.data .rdx).toNat)
    (hms : Mapped st.data.dmem (reg st.data .rsi) (reg st.data .rdx).toNat)
    (hwd : NoWrap (reg st.data .rdi) (reg st.data .rdx).toNat) (hws : NoWrap (reg st.data .rsi) (reg st.data .rdx).toNat)
    (hap : Apart (reg st.data .rdi) (reg st.data .rdx).toNat (reg st.data .rsi) (reg st.data .rdx).toNat)
    (hoff : ∀ q, InRange (reg st.data .rdi) (reg st.data .rdx).toNat q ∨
      InRange (reg st.data .rsi) (reg st.data .rdx).toNat q → ¬ scratchRet st.data (S + 8) q ∧ ¬ σ.own q)
    (hspec : MemcpySpec S) :
    step1 Host.exe st (fun callee =>
      Edge k 2631 "memcpy" st.data callee ∧ StackOk callee.data S ∧ MemcpyPre callee.data ∧
      reg callee.data .rdi = reg st.data .rdi ∧ reg callee.data .rsi = reg st.data .rsi ∧
      (reg callee.data .rdx).toNat = (reg st.data .rdx).toNat ∧
      Eventually (step1 Host.exe) (fun st' =>
        st'.pc = Host.addrOf (k + 2632) ∧ rspOf st'.data = rspOf st.data ∧ st'.data.df = false ∧
        reg st'.data .rax = reg st.data .rdi ∧
        BytesAt st'.data.dmem (reg st.data .rdi)
          (NativeRustcX64.bytesOf st.data.dmem (reg st.data .rsi) (reg st.data .rdx).toNat) ∧
        UpToScratch S MemcpyPost callee.data st'.data) callee) := by
  refine step1_mono (got_edge (l := "memcpy") hp (by decide) (by decide +kernel) memcpy_ok hrt hpc) fun c e => ?_
  have hs := hrt.1
  have ed : reg c.data .rdi = reg st.data .rdi := e.args .rdi (by simp)
  have es : reg c.data .rsi = reg st.data .rsi := e.args .rsi (by simp)
  have en : reg c.data .rdx = reg st.data .rdx := e.args .rdx (by simp)
  have hlt := (reg st.data .rdx).isLt
  have od : ∀ i < (reg st.data .rdx).toNat, ¬ scratchRet st.data (S + 8) (reg st.data .rdi + BitVec.ofNat 64 i) :=
    fun i hi => (hoff _ (.inl (inRange_add hlt hi))).1
  have os : ∀ i < (reg st.data .rdx).toNat, ¬ scratchRet st.data (S + 8) (reg st.data .rsi + BitVec.ofNat 64 i) :=
    fun i hi => (hoff _ (.inr (inRange_add hlt hi))).1
  have hpre : MemcpyPre c.data := by
    unfold MemcpyPre
    rw [ed, es, en, e.rsp]
    exact ⟨StackOk.mono (e.stack hs) (Nat.zero_le _), fun i hi => e.kept _ (hmd i hi), fun i hi => e.kept _ (hms i hi),
      hwd, hws, hap, slot_apart hs hn hwd od⟩
  refine ⟨e, e.stack hs, hpre, ed, es, by rw [en], ?_⟩
  refine (e.ret_of hspec ⟨hpre, e.stack hs, e.df.trans hdf⟩).mono fun s ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h4, ?_, ?_, h3⟩
  · obtain ⟨⟨d, h, -⟩, -⟩ := h3
    exact h.1.trans ed
  · obtain ⟨⟨d, ⟨-, h, -⟩, hsc⟩, -⟩ := h3
    simp only [ed, es, en] at h
    rw [bytesOf_congr fun i hi => e.get hs (os i hi)] at h
    refine BytesAt.of_same h fun i hi => hsc _ fun hx => ?_
    rw [NativeRustcX64.bytesOf, List.length_map, List.length_range] at hi
    refine od i hi (e.scratch_in hs ?_)
    unfold scratch InRange at hx
    unfold scratchRet InRange
    omega

/-- **A page's release** (`free`, 2642): the call of the pages' loop, with `free`'s address in R12. -/
theorem page_free {n : Nat} (hp : NativeRustcX64.Placed peCode k) (hpc : st.pc = Host.addrOf (k + 2642))
    (hrt : RtPre rt (S + 8) σ st.data) (hdf : st.data.df = false) (h12 : reg st.data .r12 = addrOf "free")
    (hl : (reg st.data .rdi, n) ∈ σ.live) (hm : Mapped st.data.dmem (reg st.data .rdi) n)
    (hw : NoWrap (reg st.data .rdi) n)
    (hoff : ∀ q, InRange (reg st.data .rdi) n q → ¬ scratchRet st.data (S + 8) q) (hspec : FreeSpec rt S) :
    step1 Host.exe st (fun callee =>
      Edge k 2642 "free" st.data callee ∧ reg callee.data .rdi = reg st.data .rdi ∧ FreePre rt S σ n callee.data ∧
      Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 2643) ∧
        rspOf st'.data = rspOf st.data ∧ st'.data.df = false ∧ FreePost rt S σ n callee.data st'.data) callee) := by
  refine step1_mono (reg_edge hp free_ok hrt.1 h12 hpc) fun c e => ?_
  have ed : reg c.data .rdi = reg st.data .rdi := e.args .rdi (by simp)
  have hlt : n < 2 ^ 64 := by have := (hrt.2.2.1.2.2 _ hl).2.2.2.1; simp only at this; omega
  have hpre : FreePre rt S σ n c.data := by
    refine ⟨e.rtPre hrt, .inr ?_⟩
    rw [ed]
    exact ⟨hl, fun i hi => e.kept _ (hm i hi), hw, fun i hi hx =>
      hoff _ (inRange_add hlt hi) (e.scratch_in hrt.1 hx)⟩
  exact ⟨e, ed, hpre, (e.ret_of (hspec σ n) ⟨hpre, e.df.trans hdf⟩).mono fun s ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, h2, h4, h3⟩⟩

end

end

#guard_axioms powers_alloc
#guard_axioms build_copy
#guard_axioms page_free

end ProverX64V3Clmul.Shim.ProveExec
