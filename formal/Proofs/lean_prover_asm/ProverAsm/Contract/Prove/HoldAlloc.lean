module

public import ProverAsm.Contract.Prove.Hold
import ProverAsm.Heavy

/-!
# The library's contracts for the runtime that holds the image's bytes

Each contract of the C library and the loader that names the runtime's state holds for `Runtime.hold F d₀` if it holds
for `rt`: `malloc`, `calloc`, `realloc`, `posix_memalign`, `free`, `__tls_get_addr`, `__cxa_thread_atexit_impl`. The
allocator hands out only memory that was the runtime's or unmapped, or the block that the caller gives, and a held byte
is none of these. The contracts of `memcpy`, `memmove`, `memset` and `bcmp` do not name the runtime.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {H : HoldSet} {S : Nat} {σ σ' : RtState}
  {m m' : MachineData} {G : BitVec 64 → Prop} {p : BitVec 64} {n : Nat}

/-- A block that a call hands out holds no byte of `H.F`. -/
theorem Handed.off (h : Handed S σ σ' G m m' p n) (hF : HeldAt H S σ m) (hG : ∀ q, H.F q → ¬ G q) (hk : HoleKept m m') :
    ∀ i < n, ¬ H.F (p + BitVec.ofNat 64 i) := fun i hi hf ↦ by
  have hn : ¬ InHole (p + BitVec.ofNat 64 i) := fun hh ↦ isNone_not_some (hk _ hh (hF.isNone hf hh)) (h.1 i hi)
  rcases (h.2.2 i hi).1 with hx | hx | hx
  · exact hF.own _ hf hn hx
  · exact isNone_not_some hx (hF.isSome hf hn)
  · exact hG _ hf hx

theorem Handed.hold (h : Handed S σ σ' G m m' p n) (hF : HeldAt H S σ m) (hG : ∀ q, H.F q → ¬ G q)
    (hk : HoleKept m m') : Handed S (σ.hold H) (σ'.hold H) G m m' p n :=
  ⟨h.1, h.2.1, fun i hi ↦ ⟨(h.2.2 i hi).1.imp_left .inl,
    fun ho ↦ ho.elim (h.2.2 i hi).2.1 (h.off hF hG hk i hi), (h.2.2 i hi).2.2⟩⟩

theorem HeldAt.end_same (hF : HeldAt H S σ m) (hk : HoleKept m m') (hl : σ'.live = σ.live) :
    HoldEnd H σ' m'.dmem :=
  ⟨fun q hq hh ↦ hk q hh (hF.isNone hq hh), fun b hb ↦ hl ▸ (hF.hid b hb).1, fun b hb ↦ hF.vis b (hl ▸ hb)⟩

theorem HeldAt.end_cons (hF : HeldAt H S σ m) (hk : HoleKept m m') (hp : ∀ i < n, ¬ H.F (p + BitVec.ofNat 64 i))
    (hl : σ'.live = (p, n) :: σ.live) : HoldEnd H σ' m'.dmem :=
  ⟨fun q hq hh ↦ hk q hh (hF.isNone hq hh), fun b hb ↦ hl ▸ List.mem_cons_of_mem _ (hF.hid b hb).1, fun b hb hL ↦ by
    rcases List.mem_cons.mp (hl ▸ hb) with rfl | hb
    · exact hp
    · exact hF.vis b hb hL⟩

theorem HeldAt.end_erase {b0 : BitVec 64 × Nat} (hF : HeldAt H S σ m) (hk : HoleKept m m') (hb0 : b0 ∉ H.L)
    (hl : σ'.live = σ.live.erase b0) : HoldEnd H σ' m'.dmem :=
  ⟨fun q hq hh ↦ hk q hh (hF.isNone hq hh), fun b hb ↦ hl ▸ (List.mem_erase_of_ne (by rintro rfl; exact hb0 hb)).mpr
    (hF.hid b hb).1, fun b hb ↦ hF.vis b (List.mem_of_mem_erase (hl ▸ hb))⟩

theorem Allocated.hold {align : BitVec 64 → Prop} (h : Allocated rt S σ σ' m m' p n align) (hF : HeldAt H S σ m) :
    Allocated (rt.hold H) S (σ.hold H) (σ'.hold H) m m' p n align := by
  obtain ⟨h1, h2, h3⟩ := h
  have hG : ∀ q, H.F q → ¬ (fun _ : BitVec 64 ↦ False) q := fun _ _ h ↦ h
  rcases h2 with ⟨e, hl⟩ | ⟨a, hh, b, hl⟩
  · exact ⟨RtPostRel.hold h1 hF hG (hF.end_same h3 hl), .inl ⟨e, hold_live_eq hl⟩, h3⟩
  · have ho := hh.off hF hG h3
    exact ⟨RtPostRel.hold h1 hF hG (hF.end_cons h3 ho hl),
      .inr ⟨a, hh.hold hF hG h3, b, hold_live_cons hl (hF.toHeld.not_hidden ho)⟩, h3⟩

end

section
variable [Host] {rt : Runtime} {H : HoldSet} {S : Nat}

theorem MallocSpec.hold (h : MallocSpec rt S) : MallocSpec (rt.hold H) S := fun σ m ⟨hp, h1, h2⟩ ↦ by
  obtain ⟨r, rfl, hr, hF⟩ := hp.unhold
  exact (h r m ⟨hr, h1, h2⟩).mono fun _ ⟨a, b, ⟨σ', hA⟩, c⟩ ↦ ⟨a, b, ⟨σ'.hold H, hA.hold hF⟩, c⟩

theorem CallocSpec.hold (h : CallocSpec rt S) : CallocSpec (rt.hold H) S := fun σ m ⟨hp, h1, h2⟩ ↦ by
  obtain ⟨r, rfl, hr, hF⟩ := hp.unhold
  exact (h r m ⟨hr, h1, h2⟩).mono fun _ ⟨a, b, ⟨σ', hA, hz⟩, c⟩ ↦ ⟨a, b, ⟨σ'.hold H, hA.hold hF, hz⟩, c⟩

theorem ReallocSpec.hold (h : ReallocSpec rt S) : ReallocSpec (rt.hold H) S :=
  fun σ n0 m ⟨hp, hb, h1, h2, h3, h4, h5⟩ ↦ by
    obtain ⟨r, rfl, hr, hF⟩ := hp.unhold
    obtain ⟨hb, hL⟩ := mem_hold.mp hb
    have hG : ∀ q, H.F q → ¬ InRange (reg m .rdi) n0 q := fun _ hq ↦ hF.not_live hb hL hq
    refine (h r n0 m ⟨hr, hb, h1, h2, h3, h4, h5⟩).mono fun _ ⟨a, b, ⟨σ', hA, hh⟩, c⟩ ↦
      ⟨a, b, ⟨σ'.hold H, ?_, hh⟩, c⟩
    rcases hA with ⟨e, hA, hl⟩ | ⟨e, hA, hH, e1, e2, hl⟩
    · exact .inl ⟨e, RtPostRel.hold hA hF (fun _ _ h ↦ h) (hF.end_same hh hl), hold_live_eq hl⟩
    · have ho := hH.off hF hG hh
      have hq := hF.toHeld.not_hidden (b := (_, _)) ho
      refine .inr ⟨e, RtPostRel.hold hA hF hG
        ⟨fun q hq hx ↦ hh q hx (hF.isNone hq hx), fun b hb ↦ ?_, fun b hb hbL ↦ ?_⟩,
        hH.hold hF hG hh, e1, e2, ?_⟩
      · rw [hl]
        exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne (by rintro rfl; exact hL hb)).mpr (hF.hid b hb).1)
      · rcases List.mem_cons.mp (hl ▸ hb) with rfl | hb
        · exact ho
        · exact hF.vis b (List.mem_of_mem_erase hb) hbL
      · exact hold_live_replace hl hq hL

theorem PosixMemalignSpec.hold (h : PosixMemalignSpec rt S) : PosixMemalignSpec (rt.hold H) S :=
  fun σ m ⟨⟨hp, h1, h2, h3, h4, h5, h6⟩, h7⟩ ↦ by
    obtain ⟨r, rfl, hr, hF⟩ := hp.unhold
    have hG : ∀ q, H.F q → ¬ InRange (reg m .rdi) 8 q := fun q hq hin ↦ by
      obtain ⟨i, hi, rfl⟩ := range_offset hin
      exact (h4 i hi).1 (.inr hq)
    have h0 : ∀ q, H.F q → ¬ (fun _ : BitVec 64 ↦ False) q := fun _ _ h ↦ h
    refine (h r m ⟨⟨hr, h1, h2, h3, fun i hi ↦ ⟨fun ho ↦ (h4 i hi).1 (.inl ho), (h4 i hi).2⟩, h5, h6⟩, h7⟩).mono
      fun _ ⟨a, b, ⟨σ', hA, hh⟩, c⟩ ↦ ⟨a, b, ⟨σ'.hold H, ?_, hh⟩, c⟩
    rcases hA with ⟨e, q, hA, hn, hw, hH, e1, hl⟩ | ⟨e, hA, hl⟩
    · have ho := hH.off hF h0 hh
      exact .inl ⟨e, q, RtPostRel.hold hA hF hG (hF.end_cons hh ho hl),
        fun p hp ↦ hp.elim (fun hp ↦ (hn p hp).imp_left .inl) fun hp ↦ .inl (.inr hp), hw, hH.hold hF h0 hh, e1,
        hold_live_cons hl (hF.toHeld.not_hidden ho)⟩
    · exact .inr ⟨e, RtPostRel.hold hA hF h0 (hF.end_same hh hl), hold_live_eq hl⟩

theorem FreeSpec.hold (h : FreeSpec rt S) : FreeSpec (rt.hold H) S := fun σ n m ⟨⟨hp, hb⟩, h1⟩ ↦ by
  obtain ⟨r, rfl, hr, hF⟩ := hp.unhold
  refine (h r n m ⟨⟨hr, hb.imp_right fun hb ↦ ⟨(mem_hold.mp hb.1).1, hb.2⟩⟩, h1⟩).mono
    fun _ ⟨a, b, ⟨σ', hA, hh⟩, c⟩ ↦ ⟨a, b, ⟨σ'.hold H, ?_, hh⟩, c⟩
  rcases hA with ⟨e, hA, hl⟩ | ⟨e, hA, hl⟩
  · exact .inl ⟨e, RtPostRel.hold hA hF (fun _ _ h ↦ h) (hF.end_same hh hl), hold_live_eq hl⟩
  · obtain ⟨hb, hL⟩ := mem_hold.mp (hb.resolve_left e).1
    exact .inr ⟨e, RtPostRel.hold hA hF (fun _ hq ↦ hF.not_live hb hL hq) (hF.end_erase hh hL hl),
      hold_live_erase hl hL⟩

theorem TlsGetAddrSpec.hold {tb : BitVec 64} (h : TlsGetAddrSpec rt S tb) : TlsGetAddrSpec (rt.hold H) S tb :=
  fun σ m ⟨hp, h1⟩ ↦ by
    obtain ⟨r, rfl, hr, hF⟩ := hp.unhold
    exact (h r m ⟨hr, h1⟩).mono fun _ ⟨a, b, ⟨σ', hA, hl, e, hh⟩, c⟩ ↦ ⟨a, b,
      ⟨σ'.hold H, RtPostRel.hold hA hF (fun _ _ h ↦ h) (hF.end_same hh hl), hold_live_eq hl, e, hh⟩, c⟩

theorem CxaThreadAtexitSpec.hold (h : CxaThreadAtexitSpec rt S) : CxaThreadAtexitSpec (rt.hold H) S :=
  fun σ m ⟨hp, h1⟩ ↦ by
    obtain ⟨r, rfl, hr, hF⟩ := hp.unhold
    exact (h r m ⟨hr, h1⟩).mono fun _ ⟨a, b, ⟨σ', hA, hl, hh⟩, c⟩ ↦ ⟨a, b,
      ⟨σ'.hold H, RtPostRel.hold hA hF (fun _ _ h ↦ h) (hF.end_same hh hl), hold_live_eq hl, hh⟩, c⟩

end

end

#guard_axioms MallocSpec.hold
#guard_axioms CallocSpec.hold
#guard_axioms ReallocSpec.hold
#guard_axioms PosixMemalignSpec.hold
#guard_axioms FreeSpec.hold
#guard_axioms TlsGetAddrSpec.hold
#guard_axioms CxaThreadAtexitSpec.hold

end ProverAsm.Runtime
