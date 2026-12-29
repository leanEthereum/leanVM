module

public import ProverAsm.Contract.Layout.Build
public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverAsm.Statement.Runtime
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# P.04: the calls of the C library from `cpu::prove_execution`, the statement

`P04Memory`: `malloc` at directive 186, `memset` at 1225, `memcpy` at 2631 and `free` at 2642. Each part gives the call's
edge, what the callee finds and what the return has.
-/

namespace Wave0.Runtime

open NativeRustcX64
open ProverAsm.Statement ProverAsm.Runtime ProverAsm.Statement.Commit.X64

@[expose] public section

/-- The actual callee entry at a pinned caller instruction: the call pushes the
address of the next directive and leaves the direction flag clear. -/
def CallEdge [Host] (k next : Nat) (l : Kraken.Label)
    (st callee : MachineState) : Prop :=
  callee.pc = Kraken.label! l ∧ rspOf callee.data = rspOf st.data - 8#64 ∧
  retOf callee.data = Host.addrOf (k + next) ∧ callee.data.df = false

/-- P.04 first powers allocation at `cpu::prove_execution` directive 186.
The real build frame holds the lookup span at RSP+160, derived at S1 from
`BuildArgs.run.span`. The positive branch puts `8*n` in RDI. Applying the
approved libc contract must actually return at directive 187 with the owned
block or a null allocation (not a generic stop). Source: `Build/{Cuts,S1}`,
`Runtime.Alloc.MallocSpec`. -/
def P04PowersAlloc [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ k σ st (a : ProverAsm.Contract.Layout.BuildArgs),
    NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k →
    st.pc = Host.addrOf (k + 186) →
    let n := a.run.span
    RtPre rt (S + 8) σ st.data → (rspOf st.data).toNat % 16 = 0 → st.data.df = false →
    WordAt st.data.dmem (rspOf st.data + 160#64) 8 n →
    0 < n → n < 2 ^ 61 → (reg st.data .rdi).toNat = 8 * n →
    MallocSpec rt S →
    step1 Host.exe st (fun callee =>
      CallEdge k 187 "malloc" st callee ∧ RtPre rt S σ callee.data ∧
      (reg callee.data .rdi).toNat = 8 * n ∧
      Eventually (step1 Host.exe) (fun st' =>
        st'.pc = Host.addrOf (k + 187) ∧ rspOf st'.data = rspOf st.data ∧ st'.data.df = false ∧
        ∃ σ', Allocated rt S σ σ' callee.data st'.data (reg st'.data .rax)
          (8 * n) (MallocAligned (8 * n))) callee)

/-- P.04 inline padding zero. Directives 1038–1049 build the pair at RSP+2192:
its first word points to RSP+240 and its second word points to the chunk view
at RSP+1344. The inline entry reloads the pair's address from RSP+320 into R14
and resolves `memset` into RBP. At 1186, `8(%r14)` loads the view. The code
checks R15 against the rounded-up chunk count, then uses it to compute the
byte offset and length for the call at 1225, returning at 1226.
Source: `Build/Cuts` (D2), `Reach.pad_frame`, `Reach.pad_enter`,
`witness::split_stack`, and `Runtime.Libc.MemsetSpec`. -/
def P04PaddingZero [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ k σ st (base : BitVec 64) n t,
    NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k →
    st.pc = Host.addrOf (k + 1186) →
    RtPre rt (S + 8) σ st.data → (rspOf st.data).toNat % 16 = 0 → st.data.df = false →
    WordAt st.data.dmem (rspOf st.data + 1344#64) 8 base.toNat →
    WordAt st.data.dmem (rspOf st.data + 1352#64) 8 65536 →
    WordAt st.data.dmem (rspOf st.data + 1360#64) 8 n →
    WordAt st.data.dmem (rspOf st.data + 2192#64) 8 (rspOf st.data + 240#64).toNat →
    WordAt st.data.dmem (rspOf st.data + 2200#64) 8 (rspOf st.data + 1344#64).toNat →
    (reg st.data .rbx).toNat = (n + 65535) / 65536 →
    reg st.data .r14 = rspOf st.data + 2192#64 →
    (reg st.data .r15).toNat = t → reg st.data .rbp = addrOf "memset" →
    65536 * t < n → Mapped st.data.dmem base (8 * n) → NoWrap base (8 * n) →
    (∀ q, InRange base (8 * n) q → ¬ scratchRet st.data (S + 8) q ∧ ¬ σ.own q) →
    MemsetSpec S →
    let dst := base + BitVec.ofNat 64 (8 * (65536 * t))
    let size := 8 * min 65536 (n - 65536 * t)
    Eventually (step1 Host.exe) (fun callee =>
      CallEdge k 1226 "memset" st callee ∧ StackOk callee.data S ∧ MemsetPre callee.data ∧
      reg callee.data .rdi = dst ∧ (reg callee.data .rsi).setWidth 8 = (0 : BitVec 8) ∧
      (reg callee.data .rdx).toNat = size ∧
      Eventually (step1 Host.exe) (fun st' =>
        st'.pc = Host.addrOf (k + 1226) ∧ rspOf st'.data = rspOf st.data ∧ st'.data.df = false ∧
        BytesAt st'.data.dmem dst (List.replicate size 0) ∧ UpToScratch S MemsetPost callee.data st'.data)
        callee) st

/-- P.04 `memcpy` after the build, at the real 2631 instruction (not the
generic function entry). The caller owns the two mapped disjoint ranges in its
ABI registers; S6 must show these are the ranges of the moved object's bytes.
The resolved target comes from the loaded GOT, not from an unbound callee.
Source: `Build/Cuts`, `b27-map.md` row 5, and `Runtime.Libc.MemcpySpec`. -/
def P04BuildCopy [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ k σ st,
    NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k →
    st.pc = Host.addrOf (k + 2631) →
    let dst := reg st.data .rdi
    let src := reg st.data .rsi
    let n := 296
    (reg st.data .rdx).toNat = n →
    RtPre rt (S + 8) σ st.data → (rspOf st.data).toNat % 16 = 0 → st.data.df = false →
    Mapped st.data.dmem dst n → Mapped st.data.dmem src n →
    NoWrap dst n → NoWrap src n → Apart dst n src n →
    (∀ q, InRange dst n q ∨ InRange src n q → ¬ scratchRet st.data (S + 8) q ∧ ¬ σ.own q) →
    MemcpySpec S →
    step1 Host.exe st (fun callee =>
      CallEdge k 2632 "memcpy" st callee ∧ StackOk callee.data S ∧ MemcpyPre callee.data ∧
      reg callee.data .rdi = dst ∧ reg callee.data .rsi = src ∧ (reg callee.data .rdx).toNat = n ∧
      Eventually (step1 Host.exe) (fun st' =>
        st'.pc = Host.addrOf (k + 2632) ∧ rspOf st'.data = rspOf st.data ∧ st'.data.df = false ∧
        reg st'.data .rax = dst ∧ BytesAt st'.data.dmem dst (bytesOf st.data.dmem src n) ∧
        UpToScratch S MemcpyPost callee.data st'.data) callee)

/-- P.04 pages release at the real S6 `free` (2642). Directive 2639 is the loop
label; 2640–2641 load the page pointer and advance the index. The concrete block named in
RDI must be live and off the stack. Only that block is retired; retain the exact
`FreePost` because the allocator may unmap it. The enclosing S6 proof must
separately identify the just-loaded pointer with the page-drop list entry.
Source: `Build/Cuts`, `Reach.page_load`, `b27-map.md` row 5, and
`Runtime.Alloc.FreeSpec`. -/
def P04PagesFree [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ k σ st n,
    NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k →
    st.pc = Host.addrOf (k + 2642) → reg st.data .r12 = addrOf "free" →
    let p := reg st.data .rdi
    RtPre rt (S + 8) σ st.data → (rspOf st.data).toNat % 16 = 0 → st.data.df = false →
    p ≠ 0 → (p, n) ∈ σ.live → Mapped st.data.dmem p n → NoWrap p n →
    (∀ q, InRange p n q → ¬ scratchRet st.data (S + 8) q) →
    FreeSpec rt S →
    step1 Host.exe st (fun callee =>
      CallEdge k 2643 "free" st callee ∧ reg callee.data .rdi = p ∧ FreePre rt S σ n callee.data ∧
      Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 2643) ∧
        rspOf st'.data = rspOf st.data ∧ st'.data.df = false ∧ FreePost rt S σ n callee.data st'.data) callee)

/-- P.04 scoped memory supplier on the same P.03 host. These are concrete call
edges, argument bindings and return obligations. Remaining early sites must be
bound by their owning callers, not inferred from this projection. -/
def P04Memory [Host] (rt : Runtime) (S : Nat) : Prop :=
  P04PowersAlloc rt S ∧ P04PaddingZero rt S ∧ P04BuildCopy rt S ∧ P04PagesFree rt S

end

end Wave0.Runtime
