"""Exercise the public CLI with weak, complete, vacuous and missing specs."""
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys
import tempfile

tool = Path(sys.argv[1]).resolve()
tests = Path(__file__).parent


def run(assembly, *args, code=1, mode='--mutate'):
    proc = subprocess.run(['dotnet', tool, assembly, mode, *args],
                          text=True, capture_output=True, timeout=90)
    if proc.returncode != code:
        sys.exit(f'Unexpected exit {proc.returncode} for {args}: {proc.stdout} {proc.stderr}')
    return proc.stdout


def report(assembly, *args, code=1, contracts=False):
    mode = '--mutate-contracts' if contracts else '--mutate'
    result = json.loads(run(assembly, '--report', 'json', '--widths', '32,64', *args, code=code, mode=mode))
    assert result['expectationsMet'] == (code == 0), result
    assert Counter(r['status'] for r in result['contracts' if contracts else 'mutations']) == result['counts']
    return result


def check(assembly, fs):
    original = assembly.read_bytes()
    result = report(assembly)
    summary = report(assembly, contracts=True)
    assert not summary['errors'], summary
    assert not result['errors'], result
    for width in (32, 64):
        def rows(name, contracts=False):
            source = summary['contracts'] if contracts else result['mutations']
            return [r for r in source if r['width'] == width and '::' + name + '(' in r['method']]

        weak_discount = 'discount' if fs else 'Discount'
        exact_discount = 'exactDiscount' if fs else 'ExactDiscount'
        assert {r['status'] for r in rows(weak_discount)} == {'survived'}
        exact_edits = rows(exact_discount)
        # The literal 10 also appears in the postcondition. Only the body changes.
        assert Counter(r['change'] for r in exact_edits) == Counter(['10 -> 9', '10 -> 11', '10 -> 20'])
        assert all(r['status'] == 'killed' and 'breaks its Ensures' in r['failure'] for r in exact_edits)
        weak_clause, = rows(weak_discount, contracts=True)
        assert weak_clause['status'] == 'required' and all(c['status'] == 'required' for c in weak_clause['callers'])
        assert {r['status'] for r in rows(exact_discount, contracts=True)} == {'uncovered'}

        weak = rows('eligible' if fs else 'Eligible')
        assert Counter(r['status'] for r in weak) == {'survived': 2, 'killed': 2}, weak
        boundary, = [r for r in weak if r['change'] == 'decimal <= -> <']
        assert boundary['status'] == 'survived' and boundary['counterexample'] == ['income = 10000'], boundary
        assert boundary['source']['line'] > 0 and boundary['site'].startswith('IL_'), boundary
        assert 'original returned true, mutant returned false' in boundary['message']
        assert any(r['change'] == '10000 -> 9999' and r['status'] == 'survived' for r in weak)
        strong = rows('exact' if fs else 'Exact')
        assert len(strong) >= 4 and all(r['status'] == 'killed' and 'cutoff' in r['detectedBy'].lower()
                                        and 'returns false' in r['failure'] for r in strong), strong
        if fs:
            continue
        clauses = rows('TwoGuarantees', contracts=True)
        assert [r['status'] for r in clauses] == ['preserved', 'required'], clauses
        assert all(len(r['callers']) == 2 and all(c['status'] == r['status'] for c in r['callers']) for r in clauses)
        assert {r['status'] for r in rows('ZeroDomain')} == {'equivalent'}
        for target in ['UnsafeCaller', 'BadOriginal']:
            assert {r['status'] for r in rows(target)} == {'inconclusive'}
            assert {r['status'] for r in rows(target, contracts=True)} == {'inconclusive'}
        assert {r['status'] for r in rows('ExtraSpec', contracts=True)} == {'inconclusive'}
        assert {r['detectedBy'] for r in rows('ExtraSpec')} == {'Discounts::CheckBody(Int32)Boolean'}
        assert {r['status'] for r in rows('HalfDiscount', contracts=True)} == {'required'}
        for target in ['Membership', 'Single']:
            guarantee, = rows(target, contracts=True)
            assert guarantee['status'] == 'required', guarantee
        assert {r['change']: r['status'] for r in rows('Cancel')} == {'Sub -> Add': 'killed', 'Add -> Sub': 'equivalent'}
        assert {r['status'] for r in rows('Max')} == {'equivalent', 'killed'}
        same, = rows('Equal')
        assert len(same['specs']) == 2 and 'Reflexive' in same['detectedBy'], same
        assert {r['status'] for r in rows('Adjust')} == {'survived'}
        assert {r['status'] for r in rows('Uncovered')} == {'uncovered'}
        assert any(r['status'] == 'killed' and 'divides by zero' in r['failure'] for r in rows('Divide'))
        for name, issue in [('Broken', 'returns false'), ('Vacuous', 'contradictory preconditions')]:
            failed = rows(name)
            assert failed and all(r['status'] == 'inconclusive' and issue in r['message'] for r in failed), failed

    exact = report(assembly, '--only', 'exact' if fs else 'Exact', code=0)
    required = report(assembly, '--only', 'discount' if fs else 'Discount', code=0, contracts=True)
    assert required['counts'] == {'required': 2}
    assert exact['mutations'] and set(exact['counts']) == {'killed'}
    if not fs:
        for name in ['Missing', 'Wrapper', 'Cutoff']:
            bad = report(assembly, '--only', name)
            assert bad['errors'] and not bad['mutations'], bad
        unsupported = report(assembly, '--only', 'Eligible', contracts=True)
        assert unsupported['errors'] and not unsupported['contracts']
        for flag in ['--infer', '--replay', '--suggest', '--fsharp-purity', '--mutate-contracts']:
            run(assembly, flag, code=2)
        run(assembly, '--report', 'msbuild', code=2)
    else:
        text = run(assembly, '--only', 'eligible', '--widths', '64')
        assert '4 mutations' in text and 'income = 10000' in text and '2 survived' in text, text
    assert assembly.read_bytes() == original


with tempfile.TemporaryDirectory() as work:
    for name in ['mutation', 'mutation-fsharp']:
        out = Path(work) / name
        subprocess.run(['dotnet', 'build', tests / name, '-o', out, '-c', 'Release', '-v:q'], check=True)
        check(out / 'Mutation.dll', name == 'mutation-fsharp')
        print(f'ok   {name} at both widths')


# Check the intended caller, even if another caller already needed that
# clause. The parser loop is checked in the self proofs.
if len(sys.argv) == 3:
    # The exact capacity implies the separate Int32 upper bound.
    capacity = report(sys.argv[2], '--only', 'TableRules::Capacity', contracts=True)
    for width in (32, 64):
        effects = [c['status'] for row in capacity['contracts'] if row['width'] == width
                   for c in row['callers'] if c['caller'].startswith('TableRules::CountLimit(')]
        assert effects == ['required', 'preserved'], capacity
    print('ok   CountLimit needs the exact key capacity at both widths')

    # For these first passes, a nonzero remainder is already nonnegative.
    retry = report(sys.argv[2], '--only', 'QueryPlan::RetryBudget', contracts=True)
    for width in (32, 64):
        for caller in ('ObligationRetry', 'CoverageRetry'):
            effects = [c['status'] for row in retry['contracts'] if row['width'] == width
                       for c in row['callers'] if c['caller'].startswith(f'CallerProofs::{caller}(')]
            assert effects == ['preserved', 'required', 'required'], retry
    print('ok   both retry paths need eligibility and exact remaining time at both widths')

    # TryReuse tests for zero (miss) and two (promote). Other values
    # all mean a hit without inserting a key.
    reuse = report(sys.argv[2], '--only', 'QueryPlan::Reuse', contracts=True)
    for width in (32, 64):
        effects = [c['status'] for row in reuse['contracts'] if row['width'] == width
                   for c in row['callers'] if c['caller'].startswith('CallerProofs::CacheLookup(')]
        assert effects == ['required', 'required', 'preserved'], reuse
    print('ok   cache lookup needs the miss and promotion rules at both widths')

    incomplete = report(sys.argv[2], '--only', 'ResultPolicy::Inconclusive', contracts=True)
    for width in (32, 64):
        effects = [c['status'] for row in incomplete['contracts'] if row['width'] == width
                   for c in row['callers'] if c['caller'].startswith('CallerProofs::ObligationOutcome(')]
        assert effects == ['required', 'required', 'preserved'], incomplete
    print('ok   obligation outcome needs both skip rules at both widths')

    for target, caller, clauses in [
        ('NumericModel::StoreWidth', 'CallerProofs::StoreByteFits', 2),
        ('StorageLayout::ByteHigh', 'CallerProofs::StoreByteFits', 1),
        ('StorageLayout::ReferenceBytes', 'StorageLayout::SequenceStride', 1),
        ('StorageLimits::GrowthLimit', 'StorageLimits::GrowthCount', 3),
        ('StorageLimits::GrowthCount', 'StorageLayout::InputGrowthLimit', 3),
        ('StorageLayout::GrowthCheck', 'StorageLayout::InputGrowthLimit', 1),
        ('StorageLimits::MaxPayload', 'StorageLayout::ArrayLimit', 1),
        ('WorkerRules::AtomicOperation', 'CallerProofs::KnownOperation', 8),
        ('ResultPolicy::VerifiedAt', 'CallerProofs::DependencyEvidence', 1),
        ('ResultPolicy::UncertainComparison', 'CallerProofs::ObligationOutcome', 1),
        ('ResultPolicy::Expected', 'CallerProofs::FailureExpectation', 1),
        ('ResultPolicy::ReasonMatches', 'CallerProofs::FailureExpectation', 1),
        ('ResultPolicy::Missing', 'CallerProofs::RunOutcome', 1),
        ('ResultPolicy::Success', 'CallerProofs::RunOutcome', 1),
        ('ResultPolicy::Status', 'CallerProofs::ReportedOutcome', 8),
        ('ResultPolicy::EditorProof', 'CallerProofs::ReportedOutcome', 1),
        ('ProofRules::BlocksCaller', 'CallerProofs::DependencyEvidence', 1),
        ('MachineRules::WitnessKind', 'CallerProofs::KnownWitnessPart', 4),
        ('SolverProtocol::Coverage', 'CallerProofs::KnownReachability', 3),
        ('QueryPlan::Complete', 'CallerProofs::BatchDisposition', 3),
        ('QueryPlan::TryMemory', 'CallerProofs::CacheEvidence', 1),
        ('SolverRules::CacheMatch', 'CallerProofs::CacheEvidence', 1),
    ]:
        result = report(sys.argv[2], '--only', target, code=0, contracts=True)
        rows = result['contracts']
        assert Counter(r['width'] for r in rows) == {32: clauses, 64: clauses}, rows
        for row in rows:
            assert any(c['caller'].startswith(caller + '(') and c['status'] == 'required'
                       for c in row['callers']), row
        print(f'ok   {caller} needs every guarantee of {target} at both widths')
