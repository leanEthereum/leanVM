# The function names of `waves.md`'s track tables (sections 3.1 to 3.6 and 7.0) as `GenF` module names, and a reader
# of those tables' `heap` column, for `capture.py`'s census. Standard library only.
import re

PANICS = ('Core.Panicking.Panic', 'Core.Panicking.PanicBoundsCheck', 'Core.Slice.Index.SliceIndexFail',
          'Core.Result.UnwrapFailed', 'Alloc.Vec.VecAnyAny.Remove.AssertFailed',
          'Alloc.Vec.VecAnyAny.SplitOff.AssertFailed', 'Core.Panicking.AssertFailedUsizeUsize',
          'Core.Panicking.AssertFailedInner', 'Core.Panicking.PanicNounwindFmt',
          'Core.Panicking.PanicConst.PanicConstDivByZero', 'Rustc.RustAllocErrorHandler', 'Rustc.RdlAllocErrorHandler',
          'Alloc.Alloc.HandleAllocError')
FROM_ITER = 'Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMap%s.FromIter'
NAMES = {
    'Bytecode::evaluate': 'Verifier.Bytecode.Bytecode.Evaluate',
    'E::mul': 'Verifier.Field.E.AsMul.Mul',
    'E::pow': 'Verifier.Field.E.Pow',
    'E::sum (verify_layer closure 3)': 'Verifier.Field.E.SumMapZipChunksEIterEVerifyLayerClosure3',
    'E::sum<Chain>': 'Verifier.Field.E.SumChainIntoIterEIntoIterE',
    'Flushes::bytecode': 'Verifier.Layout.Flushes.Bytecode',
    'Flushes::counted': 'Verifier.Layout.Flushes.Counted',
    'Flushes::memory_cols': 'Verifier.Layout.Flushes.MemoryCols',
    'Flushes::memory': 'Verifier.Layout.Flushes.Memory',
    'Flushes::state_derived': 'Verifier.Layout.Flushes.StateDerived',
    'Form::add_scaled': 'Verifier.Layout.Form.AddScaled',
    'Form::evaluate': 'Verifier.Layout.Form.Evaluate',
    'GluedWeight::evaluate': 'Verifier.Whir.GluedWeight.Evaluate',
    'Iter<Table>::fold (walk closure 2)': 'Core.Slice.Iter.IterTable.AsIterator.FoldUsizeMapFoldRefTableH135d2bfa',
    'K::inv': 'Verifier.Field.K.Inv',
    'KeccakShape::segments': 'Verifier.Keccak.KeccakShape.Segments',
    'Placement::eq_above': 'Verifier.Multilinear.Placement.EqAbove',
    'Placement::stack_point': 'Verifier.Multilinear.Placement.StackPoint',
    'RingWeight::evaluate': 'Verifier.RingSwitch.RingWeight.Evaluate',
    'Scaled::mul': 'Verifier.Field.Scaled.Mul',
    'Scaler::new': 'Verifier.Multilinear.Scaler.New',
    'Sponge::duplex': 'Verifier.Transcript.Sponge.Duplex',
    'Subspace::at': 'Verifier.Whir.Subspace.At',
    'Table::constraints': 'Verifier.Layout.Table.Constraints',
    'Transcript::merkle': 'Verifier.Transcript.Transcript.Merkle',
    'Transcript::sample': 'Verifier.Transcript.Transcript.Sample',
    'Vec<ColumnClaim>::from([_; 2])': 'Alloc.Vec.VecColumnClaim.AsFromArrColumnClaimN2.From',
    'Vec<E>::clone': 'Alloc.Vec.VecE.AsClone.Clone',
    'Vec<Form>::spec_extend': 'Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend',
    'Zip<Chunks, Iter>::new': 'Core.Iter.Adapters.Zip.ZipChunksEIterE.AsZipImplChunksEIterE.New',
    'Zip<IntoIter<usize, 2>, ..>::next':
        'Core.Iter.Adapters.Zip.ZipIntoIterUsizeN2IntoIterTU64U64EN2.AsZipImplIntoIterUsizeN2Hde75014b.Next',
    '[&[E]]::concat': 'Alloc.Slice.SliceRefSliceE.AsConcatE.Concat',
    '[&[Form]]::concat': 'Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat',
    '[Vec<E>]::concat': 'Alloc.Slice.SliceVecE.AsConcatE.Concat',
    '[usize; 2]::try_map (closure 1)': 'Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3',
    'box_new_uninit': 'Alloc.Boxed.BoxNewUninit',
    'build_layout': 'Verifier.Layout.BuildLayout',
    'bus_layout': 'Verifier.Bus.BusLayout',
    'clmul': 'Verifier.Field.Clmul',
    'col': 'Verifier.Layout.Col',
    'derive_config': 'Verifier.Whir.DeriveConfig',
    'dot': 'Verifier.Multilinear.Dot',
    'drop<BusLayout>': 'Core.Ptr.DropGlueBusLayout',
    'drop<Enumerate<IntoIter<.., 3>>>': 'Core.Ptr.DropGlueEnumerateIntoIteHf1b15719',
    'drop<Layout>': 'Core.Ptr.DropGlueLayout',
    'drop<RingWeight>': 'Core.Ptr.DropGlueRingWeight',
    'drop<Vec<(StackWeight, E)>>': 'Core.Ptr.DropGlueVecTStackWeightEE',
    'drop<Vec<(Vec<E>, Vec<E>)>>': 'Core.Ptr.DropGlueVecTVecEVecEE',
    'drop<Vec<BusBlock>>': 'Core.Ptr.DropGlueVecBusBlock',
    'drop<Vec<ColumnClaim>>': 'Core.Ptr.DropGlueVecColumnClaim',
    'drop<keccak::Claim>': 'Core.Ptr.DropGlueClaim',
    'eq_eval': 'Verifier.Multilinear.EqEval',
    'eq_kernel': 'Verifier.Multilinear.EqKernel',
    'extend_desugared (walk closure 4)': 'Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45',
    'flushes_arith': 'Verifier.Layout.FlushesArith',
    'flushes_keccak closure 3': 'Verifier.Layout.FlushesKeccak.Closure3',
    'fold_row': 'Verifier.Whir.FoldRow',
    'frobenius_8': 'Verifier.RingSwitch.Frobenius8',
    'from_elem<E>': 'Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal',
    'from_elem<Form>': 'Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal',
    'from_elem<Option<E>>': 'Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal',
    'from_elem<Vec<Form>>': 'Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal',
    'from_iter (bus closure 3)': FROM_ITER % 'H0a73a2e7',
    'from_iter (bus closure 5)': FROM_ITER % 'He708b3b5',
    'from_iter (verify_layer closure 5)': FROM_ITER % 'H4a41f075',
    'grind_check': 'Verifier.Transcript.Transcript.GrindCheck',
    'index_mle': 'Verifier.Multilinear.IndexMle',
    'keccak::open': 'Verifier.Keccak.Open',
    'keccak_f': 'Verifier.Hash.KeccakF',
    'keccak_hash': 'Verifier.Hash.KeccakHash',
    'linear_transpose<E>': 'Verifier.Keccak.LinearTransposeE',
    'main': 'Main',
    'memcmp': 'Memcmp',
    'memcpy (builtins)': 'CompilerBuiltins.Mem.Memcpy',
    'memcpy': 'Memcpy',
    'memmove (builtins)': 'CompilerBuiltins.Mem.Memmove',
    'memmove': 'Memmove',
    'memset': 'Memset',
    'multilinear_eval<E>': 'Verifier.Multilinear.MultilinearEvalE',
    'multilinear_eval<K>': 'Verifier.Multilinear.MultilinearEvalK',
    'next_scalar': 'Verifier.Transcript.Transcript.NextScalar',
    'next_scalars': 'Verifier.Transcript.Transcript.NextScalars',
    'novel_eval': 'Verifier.Whir.NovelEval',
    'poly_eval': 'Verifier.Multilinear.PolyEval',
    'powers': 'Verifier.Field.Powers',
    'prod': 'Verifier.Layout.Prod',
    'read_ood': 'Verifier.ReadOod',
    'ring_switch': 'Verifier.RingSwitch.RingSwitch',
    'sample_queries': 'Verifier.Whir.SampleQueries',
    'stack_offsets': 'Verifier.Multilinear.StackOffsets',
    'subspace_roots': 'Verifier.Whir.SubspaceRoots',
    'sumcheck': 'Verifier.Transcript.Sumcheck',
    'table_sumcheck': 'Verifier.Bus.TableSumcheck',
    'tables': 'Verifier.Layout.Tables',
    'try_from_fn (verify_layer closure 4)': 'Core.Array.TryFromFnNeverShortCircuHc949fc7d',
    'verify_bus_balance closure 0': 'Verifier.Bus.VerifyBusBalance.Closure0',
    'verify_bus_balance closure 2': 'Verifier.Bus.VerifyBusBalance.Closure2',
    'verify_bus_balance': 'Verifier.Bus.VerifyBusBalance',
    'verify_keccak': 'Verifier.Keccak.VerifyKeccak',
    'verify_layer': 'Verifier.Keccak.VerifyLayer',
    'verify_stacked_opening closure 1': 'Verifier.VerifyStackedOpening.Closure1',
    'verify_stacked_opening': 'Verifier.VerifyStackedOpening',
    'verify_whir closure 0': 'Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1.Closure0',
    'walk': 'Verifier.Walk',
}


def waves_heap(path):
    """`{module: (waves name, heap column)}` from the track tables of `waves.md`."""
    res = {}
    for line in open(path):
        cols = [x.strip() for x in line.split('|')]
        if len(cols) < 10 or not re.fullmatch(r'\d+', cols[1]):
            continue
        name, heap = cols[2], cols[8]
        if name.startswith('13 panic stubs'):
            for m in PANICS:
                res[m] = ('panic stub', heap)
            continue
        key = name.strip('`')
        if key not in NAMES:
            raise SystemExit('census_map: no module for waves.md name %r' % key)
        res[NAMES[key]] = (key, heap)
    return res


def declared_shape(heap):
    """The heap column's shape: `none`, `scoped`, `consume`, `alloc`, or `regrow` (an `alloc` that frees or regrows
    a block it is given: `regrows`, `grows`, `pushes to`, `owned`)."""
    h = heap.split(' ')[0]
    if h == 'alloc' and re.search(r'regrows|grows|pushes|owned', heap):
        return 'regrow'
    return h
