"""Exercise the public CLI with weak, complete, vacuous and missing specs."""
from collections import Counter
import json
import os
import re
from pathlib import Path
import subprocess
import sys
import tempfile
from urllib.parse import quote

tool = Path(sys.argv[1]).resolve()
tests = Path(__file__).parent


def run(assembly, *args, code=1, mode='--mutate', timeout=90):
    proc = subprocess.run(['dotnet', tool, assembly, mode, *args],
                          text=True, capture_output=True, timeout=timeout)
    if proc.returncode != code:
        sys.exit(f'Unexpected exit {proc.returncode} for {args}: {proc.stdout} {proc.stderr}')
    return proc.stdout


def report(assembly, *args, code=1, contracts=False, timeout=90):
    mode = '--mutate-contracts' if contracts else '--mutate'
    result = json.loads(run(assembly, '--report', 'json', '--widths', '32,64', *args,
                            code=code, mode=mode, timeout=timeout))
    assert result['expectationsMet'] == (code == 0), result
    assert Counter(r['status'] for r in result['contracts' if contracts else 'mutations']) == result['counts']
    return result


def external_contracts(assembly):
    lengths = report(assembly, '--only', 'Other.Example::Length', contracts=True)
    overloads = report(assembly, '--only', 'Other.Example::Get', contracts=True)
    signature = 'Other.Example::Get(Int64)Int64'
    exact = report(assembly, '--only', signature, contracts=True)
    for result in (lengths, overloads, exact):
        assert not result['errors'] and not result['partial'], result
    assert lengths['counts'] == {'required': 2, 'inconclusive': 2}, lengths
    assert overloads['counts'] == {'required': 2, 'uncovered': 2}, overloads
    assert exact['contracts'] == [r for r in overloads['contracts'] if r['method'] == signature], exact
    for width in (32, 64):
        def row(result, method):
            match, = [r for r in result['contracts'] if r['method'] == method and r['width'] == width]
            return match

        valid = row(lengths, 'Other.Example::Length(Other.Label)Int32')
        assert valid['status'] == 'required', valid
        broken = row(lengths, 'Other.Example::Length(Other.BrokenLabel)Int32')
        assert broken['status'] == 'inconclusive' and not broken['callers'], broken
        assert 'original failed: unchecked initializer Other.BrokenLabel::.ctor()' in broken['message'], broken
        checked = row(overloads, 'Other.Example::Get(Int32)Int32')
        assert checked['status'] == 'required' and checked['callers'][0]['caller'] == 'ExternalCallers::Checked(Int32)Boolean', checked
        ordinary = row(exact, signature)
        assert ordinary['status'] == 'uncovered' and not ordinary['callers'], ordinary
        assert ordinary['uncheckedCallers'] == [
            {'caller': 'ExternalCallers::Ordinary(Int64)Int64', 'reason': 'no [Prove] or method contract'}], ordinary


def external_resolution(assembly, work):
    def build(name, project, *properties):
        out = Path(work) / name
        subprocess.run(['dotnet', 'build', tests / 'mutation' / project, '-c', 'Release', '-o', out,
                        '-v:q', *properties], check=True)
        return out

    def scan(caller, method, *libraries, code=1):
        refs = [arg for library in libraries for arg in ('--ref', library)]
        return report(caller, '--no-neighbours', *refs, '--only', 'Other.Example::' + method,
                      contracts=True, code=code)

    checked = 'Get(Int32)Int32'
    ordinary = 'Get(Int64)Int64'
    library = assembly.with_name('Library.dll')
    fake = build('fake', 'Library', '-p:AssemblyName=Fake') / 'Fake.dll'
    older = build('older', 'Library', '-p:AssemblyVersion=0.9.0.0') / 'Library.dll'
    for wrong in (fake, older):
        mismatch = scan(assembly, checked, wrong)
        assert not mismatch['contracts'] and len(mismatch['errors']) == 1, mismatch
        error, = mismatch['errors']
        assert checked in error and 'assembly mismatch' in error and 'Library' in error, mismatch
        assert ('Fake' if wrong == fake else '0.9.0.0') in error, mismatch

    # A failed lookup in an ordinary caller still belongs to the selected overload set.
    partial = build('partial', 'Library', '-p:DefineConstants=CONTRACTS_FULL%3BMISSING_LONG') / 'Library.dll'
    valid = scan(assembly, checked, partial, code=0)
    assert valid['counts'] == {'required': 2} and not valid['errors'], valid
    both = scan(assembly, 'Get', partial)
    assert both['contracts'] == valid['contracts'], both
    exact = scan(assembly, ordinary, partial)
    assert not exact['contracts'] and exact['errors'] == both['errors'], exact
    ambiguous = scan(assembly, ordinary, library, fake)
    for result in (both, ambiguous):
        assert any(ordinary in e and 'ExternalCallers::Ordinary' in e for e in result['errors']), result
    assert any('more than one assembly' in e for e in ambiguous['errors']), ambiguous

    # Swap proof and ordinary builds so only one of the two projects emits clauses.
    erased = build('erased', '.', '-p:DefineConstants=NO_CONTRACTS')
    requires = scan(erased / 'Mutation.dll', 'Positive', library)
    assert requires['errors'] == ['Other.Example::Positive(Int32)Int32: no Ensures clause on this method.'], requires
    missing = scan(assembly, checked, erased / 'Library.dll')
    assert len(missing['errors']) == 1 and 'CONTRACTS_FULL' in missing['errors'][0], missing


def check(assembly, fs):
    original = assembly.read_bytes()
    result = report(assembly)
    summary = report(assembly, contracts=True)
    assert not summary['errors'], summary
    assert not result['errors'], result
    if fs:
        excluded = [s for s in result['excludedSpecs'] if '::exact(' in s['method']]
        assert len(excluded) == 1 and '::indirectAssertion(' in excluded[0]['spec'], excluded
        assert 'Boolean' in excluded[0]['reason'], excluded
        assert 'excluded Rules::indirectAssertion' in run(assembly, '--only', 'exact', code=0)
    for contracts, full, key in [(False, result, 'mutations'), (True, summary, 'contracts')]:
        stopped = report(assembly, '--budget', '1', contracts=contracts)
        assert not full['partial'] and stopped['partial'] and not stopped['errors'], stopped
        assert len(stopped[key]) == len(full[key]) and set(stopped['counts']) == {'inconclusive'}, stopped
    for width in (32, 64):
        def rows(name, contracts=False):
            source = summary['contracts'] if contracts else result['mutations']
            return [r for r in source if r['width'] == width and '::' + name + '(' in r['method']]

        # Each body has one edit. Its matching Ensures must remain intact.
        bitwise = [('unionFlags', 'Or -> And')] if fs else [('CommonBits', 'And -> Or'), ('ChangedBits', 'Xor -> Or')]
        for name, change in bitwise:
            edit, = rows(name)
            assert edit['change'] == change and edit['status'] == 'killed', edit
        if fs:
            weak, = rows('weakUnion')
            assert weak['change'] == 'Or -> And' and weak['status'] == 'survived' and weak['counterexample'], weak
            # Named predicates stay fixed. Null substitutions affect only the body.
            note = rows('note')
            assert Counter(r['status'] for r in note) == {'survived': 4, 'killed': 1}, note
            assert all(r['counterexample'] for r in note if r['status'] == 'survived'), note
            assert sum(r['change'].endswith('-> null') for r in note) == 2
            assert any(r['change'].startswith('negate') for r in note), note
            assert Counter(r['change'] for r in rows('addThree')) == Counter(['3 -> 2', '3 -> 4', 'Add -> Sub'])
            for name in ('addThree', 'aboveThree'):
                assert {r['status'] for r in rows(name)} == {'killed'}, rows(name)
            branch, swap = [r for r in rows('checkedNote') if not r['change'].endswith('-> null')]
            assert branch['status'] == 'killed' and 'Requires of Notes::short' in branch['failure'], branch
            assert 'checkedNoteFits' in branch['detectedBy'] and 'value = null' in branch['failure'], branch
            assert swap['change'] == 'Error -> Ok' and swap['status'] == 'survived', swap
            for name, status in [('exactForward', 'killed'), ('weakForward', 'survived'), ('zeroForward', 'equivalent')]:
                forward, = rows(name)
                assert forward['change'] == 'return -> 0' and forward['status'] == status, forward
            mode = rows('forwardMode')
            assert Counter((r['change'], r['status']) for r in mode) == Counter([
                ('40 -> 39', 'equivalent'), ('40 -> 41', 'equivalent'), ('return -> 0', 'killed')]), mode
            for name in ('throughConstant', 'zeroBranch', 'zeroPromise'):
                assert {r['status'] for r in rows(name)} == {'equivalent'}, rows(name)
            broken = rows('throughBroken')
            assert broken and all(r['status'] == 'inconclusive' and 'unchecked dependency Notes::broken' in
                                  r['message'] for r in broken), broken
            # An assumption blocks comparison. A failing spec still detects an edit.
            uncertain = {r['change']: r for r in rows('throughAssumption')}
            assert uncertain['3 -> 2']['status'] == 'killed', uncertain
            assert uncertain['3 -> 4']['status'] == 'inconclusive' and 'Assume' in uncertain['3 -> 4']['message']
            for name in ("bump", "judge", "chooseCase", "approve"):
                assert {r["status"] for r in rows(name)} == {"killed"}, rows(name)
            assert {"Ok -> Error", "Error -> Ok"} <= {r["change"] for r in rows("chooseCase")}
        else:
            for name in ('ExternalIncrement', 'GuardedIncrement'):
                increment, = rows(name)
                assert increment['status'] == 'killed' and 'breaks its Ensures' in increment['failure'], increment
        weak_discount = 'discount' if fs else 'Discount'
        exact_discount = 'exactDiscount' if fs else 'ExactDiscount'
        assert {r['status'] for r in rows(weak_discount)} == {'survived'}
        exact_edits = rows(exact_discount)
        # The literal 10 also appears in the postcondition. Only the body changes.
        assert Counter(r['change'] for r in exact_edits) == Counter(['10 -> 9', '10 -> 11', '10 -> 20'])
        assert all(r['status'] == 'killed' and 'breaks its Ensures' in r['failure'] for r in exact_edits)
        weak_clause, = rows(weak_discount, contracts=True)
        assert weak_clause['status'] == 'required' and all(c['status'] == 'required' for c in weak_clause['callers'])
        uncovered, = rows(exact_discount, contracts=True)
        assert uncovered['status'] == 'uncovered' and not uncovered['callers'], uncovered
        sites = {c['caller'].split('(')[0]: c['reason'] for c in uncovered['uncheckedCallers']}
        assert 'async state machine' in sites['Rules::sendLater' if fs else 'Boundaries::SendLater'], sites
        if not fs:
            assert 'no [Prove]' in sites['Boundaries::RegularCaller'], sites
            assert 'async state machine' in sites['Boundaries::SendTagged'], sites
            assert len(sites) == len(uncovered['uncheckedCallers']), sites
        assert 'unchecked' in run(assembly, '--only', exact_discount, mode='--mutate-contracts')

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
            increment, = rows('increment')
            assert increment['status'] == 'killed' and 'incrementsByOne' in increment['detectedBy'], increment
            assert increment['specs'] == ['Rules::incrementsByOne(Int32)Boolean',
                                          'Rules::throughSafety(Int32)Boolean'], increment
            for impl, detector in [('isSmall', 'smallHasSizeOne'), ('isBig', 'bigHasSizeTwo')]:
                indirect = rows(impl)
                assert len(indirect) == 4 and all(r['status'] == 'killed' for r in indirect), indirect
                assert any(detector in r['detectedBy'] for r in indirect), indirect
                assert all(sum(detector in name for name in r['specs']) == 1 for r in indirect), indirect
            assert all('weakBig' in r['specs'][0] for r in rows('isBig'))
            # A wrong indirect spec is excluded, and one that never reaches the
            # edit still proves. Neither hides that the direct spec is weak.
            large = {r['change']: r for r in rows('isLarge')}
            assert Counter(r['status'] for r in large.values()) == {'survived': 3, 'killed': 1}, large
            survivor = large['100 -> 101']
            assert [s.split('(')[0] for s in survivor['specs']] == ['Rules::weakLarge', 'Rules::zeroIsNotLarge'], survivor
            wrong = [s for s in result['excludedSpecs'] if '::isLarge(' in s['method'] and f'nint {width}' in s['reason']]
            assert len(wrong) == 1 and '::alwaysLarge(' in wrong[0]['spec'] and 'returns false' in wrong[0]['reason'], wrong
            cutoff, = [r for r in rows('isSmall') if r['change'].endswith('< -> <=')]
            assert 'n = 10 ' in cutoff['failure'], cutoff
            edits = {r['change']: r['status'] for r in rows('isOld')}
            assert edits['DateTimeOffset <= -> <'] == edits['DateTimeOffset <= -> >='] == 'uncovered', edits
            # `record` needs only the second clause of `behind`. The spec with
            # two orders, which can be one object, needs both.
            clauses = rows('behind', contracts=True)
            assert [r['status'] for r in clauses] == ['required', 'required'], clauses
            effects = [{c['caller'].split('(')[0]: c['status'] for c in r['callers']} for r in clauses]
            assert effects == [{'Rules::record': 'preserved', 'Rules::sameQuantitySameAnswer': 'required'},
                               {'Rules::record': 'required', 'Rules::sameQuantitySameAnswer': 'required'}], effects
            assert {r['status'] for r in rows('record', contracts=True)} == {'uncovered'}
            # The spec of `late` relies on the contract of `onTime`, which
            # is proved again under each edit and notices it.
            through = rows('late')
            assert len(through) >= 3 and all(r['status'] == 'killed' and 'lateOrOnTime' in r['detectedBy'] for r in through), through
            assert any('breaks its Ensures' in r['failure'] and 'Rules::onTime' in r['failure'] for r in through), through
            # An opaque helper makes the answers conditional, not unknown.
            helper = ['Rules::tag(String)Int32']
            bounds = rows('within')
            assert {r['status'] for r in bounds} == {'killed', 'survived'}, bounds
            assert all(r['opaqueAssumptions'] == helper for r in bounds), bounds
            stamp, = rows('stamp', contracts=True)
            assert stamp['status'] == 'required' and stamp['opaqueAssumptions'] == helper, stamp
            assert all(r['opaqueAssumptions'] is None for r in rows('behind', contracts=True))
            edits = rows('behind')
            assert len(edits) >= 4 and all(r['status'] == 'killed' and 'behind' in r['detectedBy'] for r in edits), edits
            assert all('sameQuantitySameAnswer' in ' '.join(r['specs']) for r in edits), edits
            continue
        assert {r['change']: r['status'] for r in rows('Past')} == {
            'DateTime >= -> >': 'killed', 'DateTime >= -> <=': 'survived'}
        assert {r['change'] for r in rows('Late')} == {'TimeSpan > -> >=', 'TimeSpan > -> <'}
        assert any(r['status'] == 'uncovered' and '> -> >=' in r['change'] for r in rows('Long'))
        positive, = rows('PositiveAfterAwait', contracts=True)
        assert positive['status'] == 'required' and 'AfterYield' in positive['callers'][0]['caller'], positive
        # The first alias case skips Next. Only distinct inputs see the edit.
        changed, = rows('Next')
        assert changed['status'] == 'killed' and 'DependencyCases::Distinct' in changed['failure'], changed
        # A newly reached invalid contract fails without the edit as well.
        invalid, = [r for r in rows('Enabled') if r['change'].endswith('-> <')]
        assert invalid['status'] == 'inconclusive' and 'unchecked dependency DependencyCases::Invalid' in invalid['failure'], invalid
        # No row lists a spec that the report excludes, whatever its status.
        ready = rows('Ready')
        assert [r['status'] for r in ready] == ['inconclusive', 'survived'], ready
        assert all(r['specs'] == ['DependencyCases::ReadyAtZero()Boolean'] for r in ready), ready
        assert any('::WrongReady(' in e['spec'] for e in result['excludedSpecs']), result['excludedSpecs']
        # Even when that dependency itself executes the mutation.
        broken, = [r for r in rows('Active') if r['change'].endswith('-> <')]
        assert broken['status'] == 'inconclusive' and 'unchecked dependency DependencyCases::AlreadyBroken' in broken['failure'], broken
        assert {r['status'] for r in rows('AfterAmbiguous')} == {'killed'}, rows('AfterAmbiguous')
        writes = rows('ThroughWrite')
        assert writes and all(r['status'] == 'inconclusive' and 'writes' in r['message'] for r in writes), writes
        helper = ['OpaqueTrials::Hash(Int32)Int32']
        for name, reason in [('UsesBrokenHash', 'unchecked dependency OpaqueTrials::BrokenHash'),
                             ('UnsupportedAfterHash', 'skipped:')]:
            row, = rows(name, contracts=True)
            assert row['status'] == 'inconclusive' and reason in row['message'], row
            assert row['opaqueAssumptions'] == helper, row
        mixed, = rows('MixedTrust', contracts=True)
        assert mixed['status'] == 'uncovered' and mixed['opaqueAssumptions'] == helper, mixed
        assert mixed['trustedContracts'] == ['OpaqueTrials::TrustedValue(Int32)Int32'], mixed
        initialized = rows('LabelLength', contracts=True)
        assert len(initialized) == 2 and all(r['opaqueAssumptions'] == helper for r in initialized), initialized
        survivors = rows('Positive')
        assert {r['status'] for r in survivors} == {'survived'}, survivors
        assert {r['change'].split()[-1]: r['opaqueAssumptions'] for r in survivors} == {'>=': None, '<': helper}, survivors
        assert {r['change'].split()[-1]: r['trustedContracts'] for r in survivors} == {
            '>=': None, '<': ['OpaqueTrials::TrustedValue(Int32)Int32']}, survivors
        # Only the first guarantee is needed by the caller's input constructor.
        nonnull, zero = rows('Name', contracts=True)
        assert nonnull['status'] == 'inconclusive' and 'unchecked initializer GeneratedLabel::.ctor' in nonnull['callers'][0]['message'], nonnull
        assert zero['status'] == 'preserved', zero
        valid, = rows('RecordLength', contracts=True)
        assert valid['status'] == 'required', valid
        invalid, = rows('BrokenLength', contracts=True)
        assert invalid['status'] == 'inconclusive' and 'unchecked initializer BrokenLabel::.ctor()' in invalid['message'], invalid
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
        # The second iteration depends on StepSize. The odd-index failure
        # exists only in an arbitrary state allowed by a weak invariant.
        step, = rows('StepSize', contracts=True)
        odd, = rows('AtOddIndex', contracts=True)
        assert step['status'] == 'required' and '(under invariant)' not in step['callers'][0]['message'], step
        assert odd['status'] == 'inconclusive' and '(under invariant)' in odd['callers'][0]['message'], odd
        # The enum contract allows either tier, so swapping the two results survives.
        membership = rows('Membership')
        assert any(r['status'] == 'survived' and r['counterexample'] for r in membership), membership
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
        byte_edits = rows('WholeBytes')
        assert Counter(r['change'] for r in byte_edits) == Counter(['8 -> 7', '8 -> 9', '8 -> 16']), byte_edits
        assert all(r['status'] == 'killed' and 'CountsBytes' in r['detectedBy'] for r in byte_edits), byte_edits
        for name, issue in [('Broken', 'returns false'), ('Vacuous', 'contradictory preconditions')]:
            failed = rows(name)
            assert failed and all(r['status'] == 'inconclusive' and issue in r['message'] for r in failed), failed

    exact = report(assembly, '--only', 'exact' if fs else 'Exact', code=0)
    required = report(assembly, '--only', 'discount' if fs else 'Discount', code=0, contracts=True)
    assert required['counts'] == {'required': 2}
    assert exact['mutations'] and set(exact['counts']) == {'killed'}
    if not fs:
        assert not any(r['method'].startswith('Other.Example::') for r in summary['contracts']), summary
        external_contracts(assembly)
        for name in ['Missing', 'Wrapper', 'Cutoff']:
            bad = report(assembly, '--only', name)
            assert bad['errors'] and not bad['mutations'], bad
        unsupported = report(assembly, '--only', 'Eligible', contracts=True)
        assert not unsupported['contracts'] and 'no Ensures clause' in unsupported['errors'][0], unsupported
        assert 'CONTRACTS_FULL' not in unsupported['errors'][0]
        missing = report(assembly, '--only', 'Missing', contracts=True)
        assert missing['errors'] == ['No method matching Missing.'], missing
        instance = report(assembly, '--only', 'InstanceGuarantee', contracts=True)
        assert 'requires a static' in instance['errors'][0] and 'CONTRACTS_FULL' not in instance['errors'][0], instance
        for flag in ['--check-callers', '--infer', '--replay', '--suggest', '--fsharp-purity', '--mutate-contracts']:
            run(assembly, flag, code=2)
        run(assembly, '--report', 'msbuild', code=2)
    else:
        text = run(assembly, '--only', 'eligible', '--widths', '64')
        assert '4 mutations' in text and 'income = 10000' in text and '2 survived' in text, text
    assert assembly.read_bytes() == original


def strengthen(assembly, fs):
    before = assembly.read_bytes()
    mode = '--strengthen-contracts'
    def trials(*args, code=0):
        result = json.loads(run(assembly, '--report', 'json', '--widths', '32,64', *args, mode=mode, code=code))
        assert result['expectationsMet'] == (code == 0) and not result['errors'], result
        assert Counter(r['status'] for r in result['strengthenings']) == result['counts'], result
        return result

    name = 'cap' if fs else 'Cap'
    text = run(assembly, '--only', name, mode=mode, code=0)
    assert 'stronger contract also holds' in text and '|| -> &&' in text, text
    full = trials(code=1 if fs else 0)
    assert not full['partial']
    for width in (32, 64):
        def rows(method, status='candidate'):
            return [r for r in full['strengthenings'] if r['width'] == width and r['status'] == status
                    and '::' + method + '(' in r['method']]
        def changes(method):
            return Counter(r['change'] for r in rows(method))

        assert changes(name) == {'|| -> &&': 1, '<= -> <': 2, '<= -> =': 2}, rows(name)
        assert all(r['source']['line'] > 0 and r['site'].startswith('IL_') for r in rows(name))
        if fs:
            assert changes('capped') == changes(name)
            assert all('::fits(' in r['expression'] for r in rows('capped'))
            # Tightening the same call in Requires would hide the counterexample.
            assert any(r['change'] == '|| -> &&' for r in rows('same', 'refuted'))
            assert changes('strict') == {'>= -> =': 1} and changes('higher') == {'>= -> >': 1}
            assert changes('smaller') == {'<= -> <': 1}
            assert changes('alwaysOk') == {'true -> false': 1} and not changes('sometimesError')
            assert any(r['change'] == 'true -> false' for r in rows('sometimesError', 'refuted'))
            assert not changes('negated')
            for method in ('rootAssume', 'callsRestricted'):
                blocked = rows(method, 'inconclusive')
                assert len(blocked) == 2 and all('Assume' in r['message'] for r in blocked), blocked
            # The index reaches the exact length. An unchanged scan summary
            # would incorrectly validate both other loop-header mutations.
            assert changes('singleton') == {'>= -> =': 1}, rows('singleton')
            assert {r['change'] for r in rows('singleton', 'refuted')} == {'|| -> &&', '>= -> >'}
            for method in ('broken', 'impossible', 'unsafeHint'):
                assert not changes(method) and len(rows(method, 'inconclusive')) == 2
        else:
            assert changes('Floor') == {'|| -> &&': 1, '>= -> >': 2, '>= -> =': 2}
            assert changes('Both') == {'<= -> =': 1, '>= -> =': 1}
            assert len({r['clause'] for r in rows('Both')}) == 2
    stopped = trials('--budget', '1', code=1)
    assert stopped['partial'] and set(stopped['counts']) == {'inconclusive'}, stopped
    for flag in ['--mutate', '--mutate-contracts', '--suggest', '--check-callers']:
        run(assembly, flag, code=2, mode=mode)
    assert assembly.read_bytes() == before


def trusted_calls(assembly):
    helper = ['Notes::upper(String)String']
    witness = ['Notes::upperKeepsTheLength(String)String']
    for name, status, code in [('caller', 'conditional', 0), ('badCaller', 'refuted', 1),
                               ('noThrowCaller', 'skipped', 1)]:
        data = json.loads(run(assembly, '--only', name, '--report', 'json', '--widths', '32,64',
                              mode='--check-callers', code=code))
        checks = [c for c in data['checks'] if c['method'] == name]
        assert {(c['width'], c['status']) for c in checks} == {(32, status), (64, status)}, checks
        for check in checks:
            if name == 'noThrowCaller':
                assert '[OpaqueDeterministic] requires' in check['message'], check
                continue
            assert check['opaqueAssumptions'] == helper, check
            assert [a['contract'] for a in check['assumptions'] if a['kind'] == 'trustedContract'] == witness, check
            if name == 'badCaller':
                assert 'breaks the Requires of Notes::label' in check['message'], check
    run(assembly, '--only', 'caller', '--require-unconditional', mode='--check-callers', code=1)

    for name, count in [('label', 1), ('twiceLabel', 2)]:
        result = report(assembly, '--only', name, '--jobs', '2', code=0)
        assert result['counts'] == {'killed': 2 * count}, result
        for width in (32, 64):
            rows = [r for r in result['mutations'] if r['width'] == width]
            assert len(rows) == count, rows
            for row in rows:
                assert row['trustedContracts'] == witness and row['opaqueAssumptions'] == helper, row
                assert 'breaks the Requires' in row['failure'], row
    text = run(assembly, '--only', 'twiceLabel', code=0)
    assert text.count('conditional on [AssumeContract] ' + witness[0]) == 2, text
    assert text.count('conditional on pure, total, deterministic ' + helper[0]) == 2, text

    # A weak, non-deterministic summary cannot witness a difference by itself.
    rows = report(assembly, '--only', 'twice')['mutations']
    assert {r['status'] for r in rows} == {'killed', 'inconclusive'}, rows
    assert all(r['trustedContracts'] == ['Notes::escaped(String)String'] and not r['opaqueAssumptions']
               for r in rows), rows
    invalid = report(assembly, '--only', 'invalidBaseline')['mutations']
    assert invalid and all(r['status'] == 'inconclusive' and 'unchecked dependency Notes::brokenWitness' in r['message']
                           for r in invalid), invalid
    for name, site in [('directBaseline', 'directWitness'), ('indirectBaseline', 'positiveHelper')]:
        rows = report(assembly, '--only', name)['mutations']
        assert {r['width'] for r in rows} == {32, 64}, rows
        assert all(r['status'] == 'inconclusive' and 'must hold without the Assume in Notes::' + site in r['message']
                   for r in rows), rows
    print('ok   caller checks and body mutations with direct and transitive trusted contracts')


def coverage(assembly):
    for name in ['size', 'twice']:
        result = report(assembly, '--only', name, contracts=True, code=0)
        assert result['counts'] == {'required': 2}, result
        assert all(row['trustedContracts'] == ['Notes::escaped(String)String'] and not row['opaqueAssumptions']
                   for row in result['contracts']), result
    assert 'conditional on [AssumeContract] Notes::escaped' in run(
        assembly, '--only', 'size', mode='--mutate-contracts', code=0)

    for method, code, verdict in [('three', 0, 'proved'), ('twoMatches', 1, 'breaks its Ensures')]:
        proof = subprocess.run(
            ['dotnet', tool, assembly, '--only', method, '--widths', '32,64'], capture_output=True, text=True, timeout=60)
        assert proof.returncode == code and proof.stdout.count(verdict) == 2 and 'skipped' not in proof.stdout, proof

    for name in ['copyFields', 'pack', 'localArgs', 'isPresent', 'isMissing', 'isBefore', 'noTabs']:
        # Comparing both sequence predicates used to exhaust a 499 MB solver.
        limits = ['--solver-memory', '256'] if name == 'noTabs' else []
        result = report(assembly, '--only', name, '--timeout', '30', *limits, timeout=420,
                        code=0 if name in ('isPresent', 'isMissing') else 1)
        assert not result['errors'] and not result['partial'], result
        for width in (32, 64):
            edits = {r['change']: r['status'] for r in result['mutations'] if r['width'] == width}
            if name == 'copyFields':
                assert len(edits) == 6 and set(edits.values()) == {'survived'}, edits
                assert {'Second -> First', 'First <-> Second', 'Second <-> Third'} <= edits.keys()
            elif name == 'pack':
                assert edits['arg 0 <-> arg 1'] == 'killed' and edits['arg 1 <-> arg 2'] == 'survived', edits
            elif name == 'localArgs':
                assert edits['arg 0 -> local 0'] == 'uncovered', edits
            elif name == 'isPresent':
                assert edits == {'arg 0 -> None': 'killed'}, edits
            elif name == 'isMissing':
                assert edits == {'arg 0 -> null': 'killed'}, edits
            elif name == 'isBefore':
                assert set(edits.values()) == {'survived', 'killed'}, edits
            else:
                assert edits['Seq.forall -> Seq.exists'] == 'survived', edits
                assert edits['lambda: 9 -> 8'] == 'survived', edits
    print('ok   conditional contracts, reused locals, field and argument edits and sequence predicates at both widths')


def regressions(assembly, expected, refuted, conditions, skipped=()):
    proc = subprocess.run(['dotnet', tool, assembly, '--report', 'json', '--widths', '32,64'],
                          capture_output=True, text=True, timeout=90)
    assert proc.returncode == 0, proc
    result = json.loads(proc.stdout)
    for width in (32, 64):
        rows = {c['method']: c for c in result['checks'] if c['width'] == width}
        assert set(rows) == set(expected.split()) | set(refuted.split()) | set(conditions) | set(skipped), rows
        for name in skipped:
            assert rows[name]['status'] == 'skipped', rows[name]
        for name in expected.split():
            assert rows[name]['status'] == 'proved', rows[name]
        for name in refuted.split():
            assert rows[name]['status'] == 'refuted', rows[name]
        for name, reason in conditions.items():
            row = rows[name]
            assert row['status'] == 'conditional' and len(row['assumptions']) == 1, row
            assert row['assumptions'][0]['message'] == reason, row


def predicates(assembly):
    regressions(assembly, 'listErrors genericHelper plainDate pair nested optional union report viaGeneric noTimeout noEdit keep disabled nestedGeneric nullPair',
                'lost', {'trimDigits': 'Assumes the match finishes within the configured timeout.',
                                   'lookahead': 'Assumes the replacement fits in a string.',
                                   'insensitive': 'Assumes the culture stays stable.'})
    for name in ['listErrors', 'genericHelper', 'plainDate', 'pair', 'keep', 'nullPair']:
        result = report(assembly, '--only', name, '--jobs', '4')
        assert not result['errors'] and not result['partial'] and 'inconclusive' not in result['counts'], result
        for width in (32, 64):
            survivors = [r['change'] for r in result['mutations'] if r['width'] == width and r['status'] == 'survived']
            assert survivors, result
            if name == 'nullPair':
                assert any('<= -> <' in edit for edit in survivors), survivors
            if name in ('listErrors', 'genericHelper'):
                assert any('> -> >=' in edit for edit in survivors), survivors
        if name == 'listErrors':
            serial = report(assembly, '--only', name, '--jobs', '1')
            assert serial == result, (serial, result)
    for name, helper, change in [('nested', 'inBounds', '|| -> &&'), ('viaGeneric', 'generic5', '<= -> <'),
                                ('nestedGeneric', 'generic5', '<= -> <')]:
        results = json.loads(run(assembly, '--only', name, '--report', 'json', '--widths', '32,64',
                                 mode='--strengthen-contracts', code=0))
        assert {r['width'] for r in results['strengthenings'] if r['status'] == 'candidate' and
                helper in r['expression'] and r['change'] == change} == {32, 64}, results
    assert 'no supported strengthening site' in run(assembly, '--only', 'noEdit', mode='--strengthen-contracts', code=0)


def validation_queries(assembly):
    # Inspect the combined query independently of machine speed. Force
    # confirmation to run out of memory only after the summary has failed.
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, PROVE_KEEP='1', TMPDIR=tmp, TMP=tmp, TEMP=tmp)
        env.pop('DOTNETPROVE_CACHE_FILE', None)
        subprocess.run(['dotnet', tool, assembly, '--only', 'checkRebuilt', '--require-unconditional'],
                       env=env, check=True, capture_output=True, timeout=60)
        joint = re.compile(r"^\(assert \(or c\d+(?: c\d+){2,}\)\)\n\(check-sat\)$", re.MULTILINE)
        assert any(joint.search(query.read_text()) for query in Path(tmp).glob('*.smt2'))

        if os.name != 'posix':
            return
        bundled = tool.parent / 'z3' / 'z3'
        if not env.get('Z3') and bundled.is_file() and os.access(bundled, os.X_OK):
            env['Z3'] = str(bundled)
        wrapper = Path(tmp) / 'memory'
        wrapper.write_text("""#!/bin/sh
if grep -q '(define-fun each_fa0 ' "$1" && grep -q '(_ bv51 32)' "$1"; then
    echo '(error "out of memory")'
    exit 101
fi
exec "${Z3:-z3}" "$@"
""")
        wrapper.chmod(0o755)
        result = subprocess.run(['dotnet', tool, assembly, '--only', 'shortText', '--mutate', '--jobs', '1',
                                 '--z3', wrapper, '--report', 'json'], env=env, text=True, capture_output=True, timeout=60)
        assert result.returncode == 1, result
        row, = [r for r in json.loads(result.stdout)['mutations'] if r['change'] == '50 -> 51']
        assert row['status'] == 'inconclusive' and 'out of memory' in row['message'], row
        assert 'Unconfirmed example' in row['failure'] and row['counterexample'] and not row['detectedBy'], row


def validation_mutations(assembly):
    validation_queries(assembly)
    regressions(assembly, 'explicitLength implicitLength tokenOrNone emptySpan sameValidity literalValidity readToken '
                'literalToken invalidToken nullBytes okOnlyWhenOrdered withoutHidden nonempty fieldValue readName '
                'onlyTwoDaysAreWeekend shiftedDays filled escaped eightCharToken eightBytes shortDate '
                'checkRebuilt readPart readItem keyIsKept limited upperPart pairPart pair readNullPair itemPart item '
                'noControls nested shortText xmlOnly bothScans upperScanned readScanned',
                'wrongTextLength unguarded wrongDecodedLength swapPlain swapEscaped neverDate tokenWithList bytesWithList '
                'differentKey overwritten shorterSpan wrongHandler',
                {'decodedLength': 'The decoded text fits in a .NET string.'})
    for name in ['neverDate', 'tokenWithList', 'bytesWithList', 'overwritten', 'shorterSpan']:
        replay = run(assembly, '--only', name, mode='--replay', code=0)
        assert 'replay #1 confirmed (returned false)' in replay, replay
    for name in ['ordered', 'withoutHidden', 'nonempty', 'readName', 'isWeekend', 'shifted']:
        limits = ['--solver-memory', '400'] if name in ('withoutHidden', 'nonempty') else []
        result = report(assembly, '--only', name, '--budget', '50000', *limits,
                        code=0 if name in ('ordered', 'isWeekend', 'shifted') else 1)
        assert not result['partial'] and not result['errors'], result
        for width in (32, 64):
            rows = [r for r in result['mutations'] if r['width'] == width]
            counts = Counter(r['status'] for r in rows)
            survivors = [r['change'] for r in rows if r['status'] == 'survived']
            assert all(r['counterexample'] for r in rows if r['status'] != 'equivalent'), rows
            if name == 'ordered':
                assert counts == {'killed': 7}, rows
                assert all('::okOnlyWhenOrdered(' in r['detectedBy'] for r in rows), rows
            elif name == 'withoutHidden':
                assert counts == {'killed': 3, 'survived': 2}, rows
                assert 'Seq.exists -> Seq.forall' in survivors, rows
            elif name == 'nonempty':
                assert counts == {'killed': 2, 'survived': 3}, rows
                swap, = [r for r in rows if r['change'] == 'Seq.exists -> Seq.forall']
                assert swap['status'] == 'survived' and '(2 chars)' in swap['message'], swap
            elif name == 'readName':
                assert counts == {'killed': 10, 'survived': 4}, rows
                assert survivors.count('50 -> 49') == 2 and '50 -> 51' in survivors, rows
                assert any('<->' in change for change in survivors), rows
            else:
                killed = {r['change'] for r in rows if r['status'] == 'killed'}
                if name == 'shifted':
                    assert {'1 -> 0', '1 -> 2', 'Sub -> Add'} <= killed, rows
                assert {'switch case 0 -> default', 'switch case 1 -> case 0',
                        'switch default -> case 0'} <= killed, rows
                assert any(r['status'] == 'equivalent' for r in rows), rows
    for name in ('upperPart', 'shortText', 'upperScanned', 'pair'):
        result = report(assembly, '--only', name)
        assert not result['partial'] and not result['errors'], result
        for width in (32, 64):
            rows = {r['change']: r for r in result['mutations'] if r['width'] == width}
            if name != 'pair':
                for change, status, size in [('50 -> 49', 'survived', 50), ('50 -> 51', 'killed', 51)]:
                    row = rows[change]
                    text = 'A' * size
                    assert row['status'] == status and row['counterexample'] == [f'value = "{text}" ({size} chars)'], row
            else:
                for change in ('arg 0 -> null', 'arg 1 -> null'):
                    assert rows[change]['status'] == 'survived' and rows[change]['counterexample'], rows

    # Three fields each run an indexed scan and a rune scan. Comparisons
    # must distinguish lengths and error order, but forwarding an unchanged
    # input in place of its validated value is equivalent on the success arm.
    result = report(assembly, '--only', 'readScanned', '--jobs', '1', '--timeout', '5',
                    '--solver-memory', '384', '--budget', '150000', timeout=180)
    assert not result['errors'] and not result['partial'], result
    for width in (32, 64):
        rows = [r for r in result['mutations'] if r['width'] == width]
        assert Counter(r['status'] for r in rows) == {'killed': 24, 'survived': 8, 'equivalent': 2}, rows
        assert all(r['counterexample'] for r in rows if r['status'] != 'equivalent'), rows
        survivors = [r['change'] for r in rows if r['status'] == 'survived']
        assert survivors.count('50 -> 49') == survivors.count('50 -> 51') == 3, survivors
        assert sum('<->' in change for change in survivors) == 2, survivors

    # A long comparison must leave time for the last edits to be tried.
    # The failing caller supplies its own example without a body comparison.
    result = json.loads(run(assembly, '--only', 'readItem', '--jobs', '1', '--budget', '30000', '--report', 'json'))
    rows = result['mutations']
    assert not result['errors'] and len(rows) == 21, result
    assert rows[-1]['status'] == 'killed' and '::keyIsKept(' in rows[-1]['detectedBy'], rows[-1]
    assert rows[-1]['message'] == rows[-1]['failure'] and rows[-1]['counterexample'], rows[-1]
    assert all('ms --budget ended' not in r['message'] for r in rows), rows
    if any("share of --budget" in r['message'] for r in rows):
        assert result['partial'], result

    # Comparing joined error lists used to exceed the default solver memory.
    result = json.loads(run(assembly, '--only', 'item', '--jobs', '2', '--report', 'json', timeout=360))
    assert not result['partial'] and not result['errors'], result
    assert result['counts'] == {'killed': 17, 'survived': 16, 'equivalent': 2}, result
    assert all(r['counterexample'] for r in result['mutations'] if r['status'] != 'equivalent'), result
    print('ok   decoding, minute boundaries, rune predicates, validation lists, switches and URI helpers at both widths')


def solver_regressions(assembly):
    regressions(assembly, 'transfer splitTransfer known upTo okOnlyWhenOrdered orderedBounded wellFormed '
                'plain readNotes visible noComma noSemicolon check readRow repeatedIsUniform '
                'label nestedLabel xmlOnly xmlRecord keepsDirect nonemptySafe read blankAndLimit', 'extraFee reversedLimit', {})
    for name, expected in [
        ('ordered', {'killed': 7}),
        ('orderedBounded', {'killed': 7}),
        ('wellFormed', {'killed': 4, 'survived': 2}),
        ('readNotes', {'killed': 13, 'survived': 5, 'equivalent': 2}),
        ('readRow', {'killed': 21, 'survived': 3}),
        ('uniform', {'killed': 2, 'survived': 5}),
        ('label', {'killed': 1, 'survived': 1}),
        ('nestedLabel', {'killed': 1, 'survived': 1}),
        ('xmlOnly', {'killed': 5, 'survived': 2}),
        ('xmlRecord', {'killed': 3, 'survived': 2}),
        ('one', {'uncovered': 2}),
        ('readSuffix', {'uncovered': 1}),
        ('readAccepted', {'equivalent': 1}),
        ('direct', {'killed': 6, 'survived': 2, 'equivalent': 1}),
        ('blankAndLimit', {'killed': 16, 'equivalent': 2}),
        ('sharedFailure', {'killed': 1, 'inconclusive': 2}),
    ]:
        # Allow for slower CI hosts while keeping the memory cap below the
        # default that exhausted the solver on neighbouring UTF-16 reads.
        result = report(assembly, '--only', name, '--solver-memory', '384', '--budget', '150000',
                        code=int(bool(expected.keys() - {'killed', 'equivalent'})), timeout=180)
        assert not result['errors'] and not result['partial'], result
        for width in (32, 64):
            rows = [r for r in result['mutations'] if r['width'] == width]
            if name == 'nestedLabel':
                # SDK 11 flattens both interpolations into one Concat array,
                # allowing one more swap across the two pairs.
                middle = [r for r in rows if r['change'] == 'arg 1 <-> arg 0']
                assert len(middle) <= 1 and all(r['status'] == 'survived' and r['counterexample'] for r in middle), rows
                rows = [r for r in rows if r not in middle]
            assert Counter(r['status'] for r in rows) == expected, rows
            assert all('out of memory' not in r['message'] for r in rows), rows
            survived = {r['change'] for r in rows if r['status'] == 'survived' and r['counterexample']}
            if name == 'label':
                swap, = [r for r in rows if r['change'] == 'arg 1 <-> arg 2']
                assert swap['status'] == 'killed' and 'Ensures' in swap['failure'], rows
                assert any(change.startswith('negate') for change in survived), rows
            if name == 'nestedLabel':
                assert all(r['change'] == 'arg 0 <-> arg 1' and r['counterexample'] for r in rows), rows
                assert len({r['site'] for r in rows}) == 2, rows
            if name in ('xmlOnly', 'xmlRecord'):
                assert 'Seq.forall -> Seq.exists' in survived, rows
                assert any(r['change'] == 'arg 1 -> arg 0' and r['status'] == 'killed' for r in rows), rows
            if name in ('one', 'direct'):
                crashes = [r for r in rows if r['change'].startswith('arg ') and r['change'].endswith('-> null')]
                assert len(crashes) == (1 if name == 'one' else 2), rows
                assert all(r['counterexample'] for r in crashes), rows
                if name == 'direct':
                    # The spec detects the bad argument at the contracted call.
                    assert all(r['status'] == 'killed' and '::keepsDirect(' in r['detectedBy'] for r in crashes), rows
                    assert all('passes null to Regressions/Issue439::check' in r['failure']
                               and r['message'] == r['failure'] for r in crashes), rows
                else:
                    # With no spec the comparison must reach the actual dereference.
                    assert all('reads the Length of null' in r['message'] for r in crashes), rows
            if name == 'readSuffix':
                crash, = rows
                assert crash['change'] == 'arg 0 -> null' and 'calls Substring of null' in crash['message'] and crash['counterexample'], rows
            if name == 'readAccepted':
                caught, = rows
                assert caught['change'] == 'arg 0 -> null' and not caught['counterexample'], rows
            if name == 'sharedFailure':
                crash, = [r for r in rows if r['change'] == 'arg 0 -> null']
                assert crash['status'] == 'inconclusive' and not crash['counterexample'], rows
            if name == 'blankAndLimit':
                assert {r['change'] for r in rows if r['status'] == 'equivalent'} == {'local 1 -> arg 2'}, rows
            if name == 'uniform':
                # Empty input fails on both bodies. The distinguishing
                # witnesses have length three and four respectively.
                assert {'3 -> 2', '3 -> 4'} <= survived, rows
            if name == 'wellFormed':
                assert 'Seq.forall -> Seq.exists' in survived, rows
            if name == 'readNotes':
                assert {'50 -> 49', '50 -> 51', '100 -> 99', '100 -> 101'} <= survived, rows
            if name == 'readRow':
                assert all('<->' in r['change'] and r['counterexample'] for r in rows if r['status'] == 'survived'), rows
    print('ok   direct transfers, contracted times and validation scans at both widths')


def uri_witnesses(assembly):
    callers = json.loads(run(assembly, 'json', '--only', 'readPart', '--check-callers',
                             '--widths', '32,64', mode='--report', code=0))
    for method in ('readPart', 'checkCode'):
        checks = [r for r in callers['checks'] if r['method'] == method]
        assert [(c['width'], c['status']) for c in checks] == [(32, 'proved'), (64, 'proved')], checks

    result = json.loads(run(assembly, 'json', '--only', 'swapped', '--widths', '32,64', mode='--report'))
    assert {c['width'] for c in result['checks']} == {32, 64}
    for row in result['checks']:
        assert row['status'] == 'refuted' and 'breaks its Ensures' in row['message'], row
        assert '(0 chars)' in row['message'] or '(1 char)' in row['message'], row

    for method, code, expected in [('strong', 0, 'killed'), ('weak', 1, 'survived')]:
        result = report(assembly, '--only', method, '--jobs', '2', code=code, timeout=180)
        for width in (32, 64):
            rows = [r for r in result['mutations'] if r['width'] == width]
            for change, size in [('500 -> 499', 500), ('500 -> 501', 501), ('> -> >=', 500), ('> -> <', None)]:
                row, = [r for r in rows if r['change'].endswith(change)]
                assert row['status'] == expected, row
                if size is not None:
                    text, _ = json.JSONDecoder().raw_decode(row['message'].split('when text = ', 1)[1])
                    assert len(text) <= 128 and len(quote(text, safe='')) == size, row
    print('ok   URI mutation witnesses at both widths')


with tempfile.TemporaryDirectory() as work:
    for name in ['collection-inputs', 'predicates-fsharp']:
        out = Path(work) / name
        subprocess.run(['dotnet', 'build', tests / name, '-o', out, '-c', 'Release', '-v:q'], check=True)
        if name == 'collection-inputs':
            regressions(out / 'Specs.dll', 'Prefix Text Numbers Links Segment Append View Sign Round',
                        'WrongPrefix NoNulls Alias NaN Beyond AtEnd BadDigits NullArray', {}, ['ResetSegment'])
        else:
            predicates(out / 'Specs.dll')
        print(f'ok   {name} at both widths')

    out = Path(work) / 'validation-mutations'
    subprocess.run(['dotnet', 'build', tests / 'validation-mutations', '-o', out, '-c', 'Release', '-v:q'], check=True)
    validation_mutations(out / 'Specs.dll')

    out = Path(work) / 'solver-regressions'
    subprocess.run(['dotnet', 'build', tests / 'solver-regressions', '-o', out, '-c', 'Release', '-v:q'], check=True)
    solver_regressions(out / 'Specs.dll')

    out = Path(work) / 'uri-mutations'
    subprocess.run(['dotnet', 'build', tests / 'uri-mutations', '-o', out, '-c', 'Release', '-v:q'], check=True)
    uri_witnesses(out / 'Specs.dll')

    out = Path(work) / 'mutation-coverage'
    subprocess.run(['dotnet', 'build', tests / 'mutation-coverage', '-o', out, '-c', 'Release', '-v:q'], check=True)
    trusted_calls(out / 'Coverage.dll')
    coverage(out / 'Coverage.dll')

    for name in ['strengthen', 'strengthen-fsharp']:
        out = Path(work) / name
        subprocess.run(['dotnet', 'build', tests / name, '-o', out, '-c', 'Release', '-v:q'], check=True)
        strengthen(out / 'Strengthen.dll', name == 'strengthen-fsharp')
        print(f'ok   {name} at both widths')

    for name in ['mutation', 'mutation-fsharp']:
        out = Path(work) / name
        subprocess.run(['dotnet', 'build', tests / name, '-o', out, '-c', 'Release', '-v:q'], check=True)
        check(out / 'Mutation.dll', name == 'mutation-fsharp')
        if name == 'mutation':
            external_resolution(out / 'Mutation.dll', work)
        print(f'ok   {name} at both widths')

    out = Path(work) / 'unsupported'
    subprocess.run(['dotnet', 'build', tests / 'inlined-contracts-fsharp', '-o', out, '-c', 'Release', '-v:q'], check=True)
    malformed = report(out / 'Specs.dll', '--only', 'sharedEnsures', contracts=True)
    assert 'a contract block that sets local' in malformed['errors'][0], malformed
    assert 'CONTRACTS_FULL' not in malformed['errors'][0], malformed


# Check the intended caller, even if another caller already needed that
# clause.
if len(sys.argv) == 3:
    # A simple name stays local. A qualified signature can target the referenced F# library.
    local = report(sys.argv[2], '--only', 'ProtocolError', contracts=True)
    assert local['errors'] == ['No method matching ProtocolError.'] and not local['contracts'], local
    signature = 'DotNetProve.Core.SolverProtocol::ProtocolError(Boolean,Boolean,Boolean,Boolean)Boolean'
    external = report(sys.argv[2], '--only', signature, code=0, contracts=True)
    assert Counter(row['width'] for row in external['contracts']) == {32: 1, 64: 1}, external
    assert external['counts'] == {'required': 2}, external

    # Witness, history, table and storage calculations share the same mask guarantee.
    core = Path(sys.argv[2]).with_name('DotNetProve.Core.dll')
    mask = report(core, '--only', 'DotNetProve.Core.QueryRules::wordMask', code=0, contracts=True)
    for width in (32, 64):
        clause, = [row for row in mask['contracts'] if row['width'] == width]
        required = {c['caller'] for c in clause['callers'] if c['status'] == 'required'}
        assert required == {'DotNetProve.Core.HistoryChecks::Member(UInt64,Int32)UInt64',
                            'DotNetProve.Core.QueryRules::Magnitude(UInt64,Int32)UInt64',
                            'DotNetProve.Core.QueryRules::NegativeBound(Int32,Int32)UInt64',
                            'DotNetProve.Core.TableRules::Capacity(Boolean,Boolean,Int32)UInt64',
                            'DotNetProve.Core.StorageLimits::MaxPayload(Int32,Boolean)UInt64'}, clause

    # A redundancy warning only tests for possible and impossible. Combining
    # another alias case also requires a valid intermediate enum value.
    union = report(sys.argv[2], '--only', 'DotNetProve.Core.InputCases::Union', code=0, contracts=True)
    for width in (32, 64):
        for caller, expected in [('AliasCoverage', ['required'] * 3),
                                 ('AliasGuard', ['required', 'required', 'preserved'])]:
            effects = [c['status'] for row in union['contracts'] if row['width'] == width
                       for c in row['callers'] if c['caller'].startswith(f'CallerProofs::{caller}(')]
            assert effects == expected, (caller, width, effects)
    print('ok   alias coverage and guard redundancy use the expected guarantees at both widths')

    # Mutate the F# assembly directly for calls within the library.
    # Exact widths, capacities and split positions imply separate bounds.
    for callee, callers, expected in [
        ('CandidateRules::Comparison', ['WorkerRules::SpecSignature'], ['required']),
        ('IlRules::WorkerInstruction', ['ScheduleSteps::LocalInstruction'], ['required']),
        ('ScheduleReduction::CanAcquire', ['ScheduleSteps::WaitsForOwner', 'WorkerRules::AcquireDepth'], ['required']),
        ('ScheduleReduction::Eligible', ['ScheduleSteps::Pruned', 'WorkerRules::SuccessorCandidates'], ['required'] * 2),
        ('ScheduleReduction::ExitsRegion', ['WorkerRules::RunFinally'], ['required']),
        ('ScheduleReduction::Independent', ['ScheduleSteps::Commute'], ['required']),
        ('ScheduleReduction::ReleaseDepth', ['ScheduleSteps::MonitorDepth'], ['required'] * 2),
        ('ScheduleReduction::SleepCandidates', ['WorkerRules::SuccessorCandidates'], ['required'] * 5),
        ('ScheduleReduction::ValidWorkers', ['WaitGraph::CanCycle'], ['required']),
        ('ScheduleSteps::AtomicArity', ['ScheduleSteps::AtomicIndex', 'WorkerDispatch::AtomicField'], ['required']),
        ('ScheduleSteps::AtomicIndex', ['WorkerDispatch::AtomicField'], ['required', 'required', 'preserved']),
        ('ScheduleSteps::Commute', ['WorkerDispatch::Independent'], ['required']),
        ('ScheduleSteps::FollowWait', ['WaitGraph::firstRepeat'], ['required']),
        ('ScheduleSteps::MonitorDepth', ['WaitGraph::Enter', 'WaitGraph::Release'], ['required', 'preserved']),
        ('ScheduleSteps::NextSleep', ['WorkerDispatch::Defer'], ['required', 'preserved']),
        ('ScheduleSteps::Pruned', ['WorkerDispatch::Candidates'], ['required']),
        ('ScheduleSteps::WaitsForOwner', ['WaitGraph::BlockingOwner'], ['required']),
        ('WaitGraph::Owner', ['WaitGraph::CycleStart'], ['preserved', 'required']),
        ('WaitGraph::Release', ['WaitGraph::Enter'], ['required', 'preserved']),
        ('WaitGraph::firstRepeat', ['WaitGraph::CycleStart'], ['required']),
        ('WorkerRules::AcquireDepth', ['ScheduleSteps::MonitorDepth'], ['required'] * 2),
        ('WorkerRules::ArgumentStart', ['ScheduleSteps::AtomicIndex', 'WaitGraph::GateIndex'], ['required'] * 2),
        ('WorkerRules::AtomicOperation', ['WorkerDispatch::Updated'], ['required'] * 9),
        ('WorkerRules::ContainsWorker',
            ['ScheduleSteps::FollowWait', 'WorkerDispatch::Defer', 'WorkerRules::SuccessorCandidates'], ['required']),
        ('WorkerRules::IncludeWorker',
            ['ScheduleSteps::NextSleep', 'WaitGraph::firstRepeat'], ['preserved', 'preserved', 'required', 'required']),
        ('WorkerRules::ReturnsUpdated', ['WorkerDispatch::Updated'], ['required']),
        ('WorkerRules::RunFinally', ['WorkerDispatch::ExitRegion'], ['required']),
        ('WorkerRules::SuccessorCandidates', ['WorkerDispatch::Candidates'], ['required', 'required', 'preserved']),
        ('WorkerRules::SynchronizationSignature', ['WorkerDispatch::Synchronization'], ['required']),
        ('OverflowMath::ArithmeticBits', ['OverflowMath::ExactArithmeticWidth'], ['preserved', 'required']),
        ('OverflowMath::Views', ['OverflowMath::ArithmeticViews'], ['required'] * 3),
        ('SolverRules::FirstPass', ['QueryPlan::ReplaySeconds', 'QueryPlan::LocalSeconds'], ['preserved', 'required']),
        ('SolverRules::CacheMatch', ['QueryPlan::Match'], ['required']),
        ('SolverRules::ModelDepth', ['QueryPlan::ModelStep'], ['required'] * 2),
        ('SolverRules::CacheSize', ['QueryPlan::ReadCache'], ['required']),
        ('SolverProtocol::Coverage', ['QueryPlan::KeepLocal'], ['preserved', 'required', 'preserved']),
        ('SolverProtocol::Batch', ['QueryPlan::Complete'], ['required'] * 3),
        ('SolverProtocol::RetryUniversal', ['QueryPlan::Recheck'], ['required']),
        ('SolverProtocol::RetryIsolated', ['QueryPlan::RetryBudget'], ['required']),
        ('SolverProtocol::AfterTrial', ['QueryPlan::CoverageBudget'], ['required'] * 2),
        ('SolverProtocol::ProbeBudget', ['QueryPlan::CoverageBudget'], ['preserved', 'required']),
        ('QueryRules::Timeout', ['QueryPlan::MillisecondBudget', 'QueryPlan::ReplaySeconds'], ['preserved', 'required']),
        ('QueryRules::Remaining', ['QueryPlan::RetryBudget'], ['required']),
        ('SolverTimeout::Milliseconds', ['QueryPlan::MillisecondBudget'], ['preserved', 'required']),
        ('QueryPlan::Match', ['QueryPlan::TryMemory'], ['required']),
        ('TableRules::EntryBits', ['TableRules::Capacity'], ['preserved', 'required']),
        ('TableRules::Capacity', ['TableRules::CountLimit'], ['required', 'preserved']),
        ('TableRules::ReadsValue', ['TableRules::KeyOperation'], ['required']),
        ('MemoryRanges::FitsRegion', ['InitializerRules::FitsSection', 'ByteRanges::InBounds'], ['required']),
        ('MemoryRanges::ByteOffset', ['ByteRanges::ScaledBytes', 'TextMemory::Bytes'], ['required']),
        ('TextMemory::Bytes', ['TextMemory::Offset', 'TextMemory::StoredBytes'], ['required']),
        ('ConstantBits::ArithmeticShiftRight', ['ConstantEvaluator::Shift'], ['required'] * 2),
        ('ConstantBits::CanFoldSignedDivision', ['WordOperations::DivideWords'], ['required']),
        ('ConstantBits::LogicalShiftRight', ['ConstantEvaluator::Shift'], ['required']),
        ('ConstantBits::Mask', [
            'WordOperations::DivideWords', 'ConstantEvaluator::Normalize', 'ConstantEvaluator::Shift',
            'ConstantBits::SignExtend', 'ConstantBits::ResizeWord', 'ConstantBits::CanFoldSignedDivision',
            'ConstantBits::ShiftLeft', 'ConstantBits::LogicalShiftRight', 'ConstantBits::SignedOrder',
            'IntegerConversions::Maximum', 'IntegerConversions::Minimum', 'NumericCalls::DecimalMaximum',
            'NumericCalls::FloatLimit', 'NumericCalls::FloatMask', 'NumericModel::QuietNaNMask',
            'NumericModel::SignMask'], ['required']),
        ('ConstantBits::ShiftLeft', ['ConstantEvaluator::Shift'], ['preserved', 'required']),
        ('ConstantBits::SignExtend', [
            'WordOperations::DivideWords', 'ConstantEvaluator::Shift', 'ConstantEvaluator::SignedComparison',
            'ConstantBits::ResizeWord', 'ConstantBits::CanFoldSignedDivision',
            'ConstantBits::ArithmeticShiftRight', 'ConstantBits::SignedOrder'], ['preserved'] * 3),
        ('ConstantBits::SignedOrder', [
            'WordOperations::Compare', 'ConstantEvaluator::SignedComparison'], ['required'] * 2),
        ('ConstantEvaluator::Normalize', ['WordOperations::WrapOffset'], ['required']),
        ('ConstantEvaluator::SignedComparison', ['WordOperations::Compare'], ['required']),
        ('ConstantEvaluator::SignedDivision', ['WordOperations::DivideWords'], ['required'] * 2),
        ('ConstantEvaluator::UnsignedComparison', ['WordOperations::Compare'], ['required']),
        ('WordShifts::Arithmetic', [
            'ConstantEvaluator::Shift', 'ConstantBits::SignExtend', 'ConstantBits::ArithmeticShiftRight'], ['required']),
        ('WordShifts::Left', [
            'ConstantEvaluator::Normalize', 'ConstantEvaluator::Shift', 'ConstantBits::Mask',
            'ConstantBits::SignExtend', 'ConstantBits::ResizeWord', 'ConstantBits::CanFoldSignedDivision',
            'ConstantBits::ArithmeticShiftRight', 'ConstantBits::LogicalShiftRight',
            'ConstantBits::SignedOrder', 'IntegerConversions::Maximum', 'NumericCalls::FloatLimit',
            'NumericCalls::FloatMask'], ['required']),
        ('WordShifts::Right', [
            'ConstantEvaluator::Normalize', 'ConstantEvaluator::Shift', 'ConstantBits::Mask',
            'ConstantBits::ArithmeticShiftRight', 'ConstantBits::ShiftLeft', 'ConstantBits::LogicalShiftRight'], ['required']),
        ('FloatRules::ArithmeticOperator', ['NumericCalls::FloatBinary'], ['required'] * 6),
        ('FloatRules::ArithmeticWidth', ['NumericCalls::Promote'], ['required'] * 2),
        ('FloatRules::CanConvertToInteger', ['NumericCalls::ConversionWidth'], ['required']),
        ('FloatRules::Format', ['NumericCalls::Promote'], ['required']),
        ('FloatRules::MagnitudeMask', ['NumericCalls::FloatMask'], ['required']),
        ('FloatRules::PredicateName', ['NumericCalls::FloatTest'], ['required']),
        ('FloatRules::PredicateSignature', ['NumericCalls::FloatTest'], ['required']),
        ('FloatRules::SaturationMinimum', ['NumericCalls::FloatLimit'], ['required']),
        ('IntegerConversions::Maximum', ['NumericCalls::DecimalMaximum', 'NumericCalls::FloatLimit'], ['required']),
        ('IntegerConversions::Minimum', ['FloatRules::SaturationMinimum'], ['required']),
        ('IntegerConversions::TargetBits', ['IntegerConversions::StackBits'], ['required']),
        ('NumericCalls::DecimalBits', ['NumericCalls::DecimalMaximum'], ['required']),
        ('NumericModel::FloatFormat', ['FloatRules::Format'], ['required'] * 3),
        ('NumericModel::FloatOperation', ['NumericCalls::Arithmetic'], ['required']),
        ('NumericModel::SignMask', ['FloatRules::MagnitudeMask', 'NumericCalls::FloatMask'], ['required']),
        ('NumericModel::Unordered', ['NumericCalls::NegateRelation'], ['required']),
        ('PrimitiveRules::Signed', ['NumericCalls::DecimalInput', 'NumericCalls::DecimalMaximum'], ['required']),
        ('ScalarLayout::AcceptsDecimalArgument', ['NumericCalls::ConvertDecimal'], ['required']),
        ('ScalarLayout::DecimalOperator', ['NumericCalls::DecimalTest'], ['required']),
        ('ScalarLayout::SystemMath', ['NumericCalls::MathTarget'], ['required']),
        ('ControlFlow::ForwardTarget', ['InstructionStream::FoldTarget'], ['required']),
        ('DecodeRules::FixedEnd', ['InstructionStream::Next'], ['required', 'preserved']),
        ('DecodeRules::FixedOperandSize', ['InstructionStream::Operand', 'DecodeRules::LocalOperandSize', 'DecodeRules::FixedEnd'], ['required']),
        ('DecodeRules::LocalOperandSize', ['InstructionStream::LocalBytes', 'InstructionStream::Local'], ['required']),
        ('ExecutionRules::CallWindow', ['InstructionStream::ArgumentWindow'], ['preserved', 'required']),
        ('ExecutionRules::ReceiverIndex', ['InstructionStream::Receiver'], ['required', 'required']),
        ('IlOperands::ArgumentSlots', ['InstructionStream::ArgumentCount'], ['required']),
        ('IlOperands::DirectTarget', ['InstructionStream::Jump'], ['required']),
        ('IlOperands::InvalidArgument', ['InstructionStream::BadSlot'], ['required']),
        ('IlOperands::InvalidLocal', ['InstructionStream::BadSlot'], ['required']),
        ('IlOperands::LoadsLocal', ['InstructionStream::LocalAction'], ['required']),
        ('IlOperands::SwitchEnd', ['InstructionStream::TableEnd'], ['required']),
        ('IlOperands::SwitchInstructionEnd', ['InstructionStream::Next'], ['required']),
        ('IlRules::DirectBranch', ['InstructionStream::Jump'], ['required']),
        ('IlRules::ReceiverDepth', ['InstructionStream::Receiver'], ['required']),
        ('InstructionSemantics::ShortBranch', ['InstructionStream::Jump'], ['required']),
        ('InstructionStream::IsArgument', ['InstructionStream::BadSlot'], ['required']),
        ('InstructionStream::Target', ['InstructionStream::Jump'], ['required', 'required']),
        ('IlRules::|Opcode|_|', [
            'IlRules::Prefix', 'InstructionEffects::ReferencesMethod', 'ScheduleSteps::AwaiterAddress',
            'ScheduleSteps::ForkSetup', 'ScheduleSteps::LocalInstruction', 'ScheduleSteps::SpillTarget',
            'DecodeRules::FixedOperandSize', 'IntegerConversions::SignedTarget',
            'IntegerConversions::StackBits', 'IntegerConversions::TargetBits'], ['required']),
        ('IlRules::|Between|_|', [
            'IlRules::WorkerInstruction', 'InstructionSemantics::ShortBranch', 'DecodeRules::FixedOperandSize',
            'IntegerConversions::CheckedUnsignedSource'], ['required']),
        ('ControlFlow::BranchTarget', ['ControlFlow::ForwardTarget', 'IlOperands::DirectTarget', 'InstructionStream::Target'], ['required']),
        ('IlRules::BranchDelta', ['IlOperands::DirectTarget'], ['required']),
        ('IlRules::CallPops', ['IlOperands::ArgumentSlots', 'ExecutionRules::CallWindow'], ['required']),
        ('IlRules::FallsThrough', ['IlOperands::FallsOffEnd'], ['required']),
        ('IlRules::Prefix', ['IlOperands::FallsOffEnd'], ['required']),
        ('IlOperands::ArgumentLoad', ['IlOperands::ArgumentIndex', 'InstructionStream::Argument'], ['required']),
        ('IlOperands::ArgumentIndex', ['IlOperands::InvalidArgument', 'InstructionStream::IsArgument'], ['required']),
        ('IlOperands::LocalIndex', ['IlOperands::InvalidLocal', 'InstructionStream::Local', 'DecodeRules::LocalOperandSize'], ['required']),
        ('IlOperands::SwitchSize', ['IlOperands::SwitchInstructionEnd'], ['required']),
        ('IlOperands::InstructionEnd', ['IlOperands::SwitchInstructionEnd', 'DecodeRules::FixedEnd'], ['required', 'preserved']),
        ('ControlFlow::EntryClause', ['ControlFlow::EndsClause', 'BlockRules::Entry'], ['required']),
        ('ControlFlow::EndsClause', ['BlockRules::Ends'], ['required']),
        ('ControlFlow::CallStatement', ['BlockRules::Statement'], ['required']),
        ('IlOperands::StoresLocal', ['BlockRules::LocalAccess', 'InstructionStream::LocalAction'], ['required']),
        ('InstructionSemantics::NegatesTest', ['BlockRules::BranchKind'], ['required']),
        ('InstructionSemantics::BranchOperator', ['BlockRules::BranchTest'], ['required']),
        ('ExecutionRules::TruthBranch', ['BlockRules::BranchKind'], ['required']),
        ('ExecutionRules::CanWrap', ['ExecutionRules::TraceArithmetic'], ['required']),
        ('BlockRules::BranchKind', ['BlockRules::BranchTest'], ['required']),
        ('BlockRules::Entry', ['BlockRules::Ends'], ['required']),
        ('IlRules::SmallConstant', ['InstructionEffects::IntegerLiteral', 'InstructionStream::ImplicitInt'], ['preserved', 'required']),
        ('InitializerRules::StaticStorage', ['ByteRanges::StaticData'], ['required']),
        ('InitializerRules::BlobLayout', ['ByteRanges::Blob'], ['required']),
        ('InitializerRules::FitsSection', ['ByteRanges::CanRead'], ['required']),
        ('InitializerRules::Split', ['ByteRanges::Middle', 'ByteRanges::RightHalf'], ['preserved', 'required']),
        ('MachineRules::FieldHigh', ['ByteRanges::ByteHigh', 'HistoryChecks::FieldEnd'], ['required']),
        ('MachineRules::DomainBits', ['HistoryChecks::StateWidth'], ['required'] * 2),
        ('MachineRules::Predicate', ['HistoryChecks::Predicate'], ['required']),
        ('MachineRules::InitialAnswer', ['HistoryChecks::ValidInitial'], ['required']),
        ('MachineRules::WitnessKind', ['HistoryChecks::TransitionChecks'],
         ['preserved', 'required', 'preserved', 'preserved']),
        ('MachineRules::FinalCover', ['HistoryChecks::SourceCover'], ['required']),
        ('SolverProtocol::Coverage', ['HistoryChecks::Successor'], ['required', 'required', 'preserved']),
        ('HistoryChecks::StateWidth', ['HistoryChecks::RecordWidth'], ['required']),
        ('HistoryChecks::RecordWidth', ['HistoryChecks::FieldEnd'], ['required'] * 2),
        ('HistoryChecks::FieldEnd', ['HistoryChecks::FieldAllowed'], ['required'] * 2),
        ('ByteRanges::ByteHigh', ['ByteRanges::ByteLow'], ['required']),
        ('ByteRanges::Bits', [
            'ByteRanges::ByteLow', 'ScalarLayout::IntegerBits', 'NumericCalls::DecimalBits',
            'NumericCalls::FloatWidth'], ['required']),
        ('PrimitiveRules::FixedBytes', [
            'ScalarLayout::Size', 'ScalarLayout::IntegerBits', 'NumericCalls::DecimalBits',
            'NumericCalls::FloatWidth'], ['required']),
        ('PrimitiveRules::StorageBytes', ['ScalarLayout::Size'], ['required']),
        ('PrimitiveRules::IntegerStackWidth', ['ScalarLayout::StackBits'], ['required']),
        ('PrimitiveRules::FrameworkAssembly', [
            'ScalarLayout::AbsoluteInteger', 'WorkerDispatch::Synchronization', 'NumericCalls::DecimalTest'], ['required']),
        ('PrimitiveRules::DecimalInteger', [
            'ScalarLayout::AcceptsDecimalArgument', 'NumericCalls::ConvertDecimal', 'NumericCalls::DecimalBits',
            'NumericCalls::DecimalInput'], ['required']),
        ('ScalarLayout::Native', ['ScalarLayout::Size'], ['required']),
        ('ScalarLayout::LoadBits', ['ScalarLayout::LoadStackBits', 'ScalarLayout::LoadWidth'], ['required']),
        ('ScalarLayout::LoadStackBits', ['ScalarLayout::LoadWidth'], ['required']),
        ('ScalarLayout::StackBits', ['ScalarLayout::LoadWidth'], ['preserved', 'required']),
        ('ByteRanges::RightHalf', ['ByteRanges::Middle'], ['preserved', 'required']),
        ('ByteRanges::FitsOffset', ['ByteRanges::KnownBytes', 'ByteRanges::ScaledBytes', 'StorageLayout::CopyFits'], ['required']),
        ('ByteRanges::ScaledBytes', ['ByteRanges::KnownBytes', 'StorageLayout::CopyFits'], ['required', 'preserved']),
        ('StorageLimits::StringLimit', ['StorageLimits::ConcatLimit'], ['required']),
        ('StorageLimits::HeaderBytes', ['StorageLimits::MaxPayload'], ['required']),
        ('StorageLimits::PayloadBytes', ['StorageLimits::MaxPayload'], ['preserved', 'required']),
        ('MemoryRanges::FieldEnd', ['StorageLayout::RowBytes'], ['required']),
        ('StorageLayout::ReferenceBytes', ['StorageLayout::SequenceStride'], ['required']),
        ('StorageLimits::GrowthCount', ['StorageLayout::InputGrowthLimit'], ['required'] * 3),
        ('StorageLayout::GrowthCheck', ['StorageLayout::InputGrowthLimit'], ['required']),
        ('StorageLimits::MaxPayload', ['StorageLayout::ArrayLimit'], ['required']),
        ('StorageLayout::ArrayCapacityForPayload', ['StorageLayout::ArrayLimit'], ['required']),
        ('StorageLimits::ElementLimit', ['StorageLayout::ArrayCapacityForPayload'], ['required'] * 2),
        ('StorageLimits::BufferRoom', ['StorageLimits::GrowthCount'], ['required']),
        ('StorageLimits::GrowthLimit', ['StorageLimits::GrowthCount'], ['required'] * 3),
    ]:
        target = 'DotNetProve.Core.' + callee
        # Each clause rechecks every caller at both widths. Without the low
        # bits of SignExtend, two callers each need a slow proof about nested
        # variable shifts. This limit only stops a hung run.
        result = report(core, '--only', target, code=1 if 'preserved' in expected else 0, contracts=True, timeout=300)
        assert not result['partial'] and not result['errors'], result
        for width in (32, 64):
            for caller in callers:
                effects = [c['status'] for row in result['contracts'] if row['width'] == width
                           for c in row['callers'] if c['caller'].startswith(f'DotNetProve.Core.{caller}(')]
                assert effects == expected, (target, caller, width, effects)
        print(f'ok   {target} has the expected effect on each F# caller at both widths')

    # Each target has a caller that needs every clause. The other caller
    # can infer some guarantees from the remaining postconditions.
    for target, callers in [
        ('ExecutionRules::ComparisonKind', {
            'BlockRules::BranchTest': ['required', 'required', 'preserved'],
            'WordOperations::Compare': ['required'] * 3,
        }),
        ('ScalarLayout::OrderOperator', {
            'ScalarLayout::DecimalOperator': ['preserved'] * 4 + ['required'],
            'NumericCalls::FloatBinary': ['required'] * 5,
            'TimeRules::Comparison': ['required'] * 5,
        }),
    ]:
        result = report(core, '--only', 'DotNetProve.Core.' + target, code=0, contracts=True)
        assert not result['partial'] and not result['errors'], result
        for width in (32, 64):
            for caller, expected in callers.items():
                effects = [c['status'] for row in result['contracts'] if row['width'] == width
                           for c in row['callers'] if c['caller'].startswith(f'DotNetProve.Core.{caller}(')]
                assert effects == expected, (target, caller, width, effects)
        print(f'ok   {target} has the expected effect on each F# caller at both widths')

    # For these first passes, a nonzero remainder is already nonnegative.
    retry = report(sys.argv[2], '--only', 'DotNetProve.Core.QueryPlan::RetryBudget', contracts=True)
    for width in (32, 64):
        for caller in ('ObligationRetry', 'CoverageRetry'):
            effects = [c['status'] for row in retry['contracts'] if row['width'] == width
                       for c in row['callers'] if c['caller'].startswith(f'CallerProofs::{caller}(')]
            assert effects == ['preserved', 'required', 'required'], retry
    print('ok   both retry paths need eligibility and exact remaining time at both widths')

    # TryReuse tests for zero (miss) and two (promote). Other values
    # all mean a hit without inserting a key.
    reuse = report(sys.argv[2], '--only', 'DotNetProve.Core.QueryPlan::Reuse', contracts=True)
    for width in (32, 64):
        effects = [c['status'] for row in reuse['contracts'] if row['width'] == width
                   for c in row['callers'] if c['caller'].startswith('CallerProofs::CacheLookup(')]
        assert effects == ['required', 'required', 'preserved'], reuse
    print('ok   cache lookup needs the miss and promotion rules at both widths')

    incomplete = report(sys.argv[2], '--only', 'DotNetProve.Core.OutcomePolicy::Inconclusive', contracts=True)
    for width in (32, 64):
        effects = [c['status'] for row in incomplete['contracts'] if row['width'] == width
                   for c in row['callers'] if c['caller'].startswith('CallerProofs::ObligationOutcome(')]
        assert effects == ['required', 'required', 'preserved'], incomplete
    print('ok   obligation outcome needs both skip rules at both widths')

    # Knowing the exact merged bound already implies the separate upper limits.
    bounds = report(sys.argv[2], '--only', 'DotNetProve.Core.OutcomePolicy::Bound', contracts=True)
    for width in (32, 64):
        effects = [c['status'] for row in bounds['contracts'] if row['width'] == width
                   for c in row['callers'] if c['caller'].startswith('CallerProofs::CaseBounds(')]
        assert effects == ['required', 'preserved'], bounds
    print('ok   merging alias cases needs the exact bound at both widths')

    # The exact byte count for short constructed strings implies the 128-byte cap.
    stored = report(sys.argv[2], '--only', 'DotNetProve.Core.TextMemory::StoredBytes', contracts=True)
    for width in (32, 64):
        effects = [c['status'] for row in stored['contracts'] if row['width'] == width
                   for c in row['callers'] if c['caller'].startswith('CallerProofs::ConstructedStringBytes(')]
        assert effects == ['required', 'preserved'], stored
    print('ok   constructed strings need the exact byte count at both widths')

    # LoadWidth states the exact stack width in two independent ways.
    # Removing either alone leaves the other, which also implies the lower bound.
    mixed = {}
    for target, callers, expected in [
        # The delimiter and prefix clauses already imply the length bound.
        ('DotNetProve.Core.TypeNames::Short', ['MethodKey'], ['preserved', 'required', 'required']),
        # The general quotient and remainder rule already covers division by one.
        ('DotNetProve.Core.WordOperations::UnsignedDivision', ['DivideByOneOrTwo'], ['required', 'preserved']),
        # The exact argument count also bounds it, including a missing module receiver.
        ('DotNetProve.Core.TableRules::ArgumentCount', ['TableReceiver'], ['preserved', 'required']),
        # Either the midpoint formula or the right child's length fixes the split.
        ('DotNetProve.Core.ByteRanges::Middle', ['InitializerLookup'], ['preserved'] * 3),
        ('DotNetProve.Core.ByteRanges::RightHalf', ['InitializerLookup'], ['preserved', 'required']),
        # Either the byte's exact start or its distance from the high bit determines it.
        ('DotNetProve.Core.ByteRanges::ByteLow', ['StoreByteFits'], ['preserved'] * 3),
        # A low word or an identity for stride one cannot size a general region.
        ('DotNetProve.Core.WordOperations::Product', ['ScaledRegion'], ['preserved', 'required', 'preserved']),
        ('DotNetProve.Core.ScalarLayout::LoadWidth', ['IntegerLoad', 'StoreFootprint'], ['preserved'] * 3),
        ('DotNetProve.Core.ScalarLayout::Size', ['IntegerSlot'], ['required', 'preserved']),
        ('DotNetProve.Core.ScalarLayout::IntegerBits', ['IntegerSlot'], ['required', 'preserved']),
        ('DotNetProve.Core.OverflowMath::ArithmeticViews', ['ArithmeticChecks'], ['preserved', 'required']),
        ('DotNetProve.Core.OverflowMath::ComparisonBits', ['ComparisonWidth'], ['required', 'preserved', 'required']),
        # The exact masks and powers imply the sign-bit and range guarantees.
        ('DotNetProve.Core.NumericCalls::FloatMask', ['FloatSign'], ['required', 'preserved']),
        ('DotNetProve.Core.NumericModel::PackedPower', ['WitnessScale'], ['preserved', 'required']),
        # The switch and fixed readers use different end calculations.
        ('DotNetProve.Core.InstructionStream::Next', ['SwitchTable'], ['preserved', 'required', 'preserved']),
        ('DotNetProve.Core.InstructionStream::Next', ['OperandSpan'], ['preserved', 'preserved', 'required']),
        ('DotNetProve.Core.InstructionStream::Operand', ['OperandSpan', 'LoopLocal'], ['required', 'preserved']),
        ('DotNetProve.Core.InstructionStream::Jump', ['LoopJump'], ['required', 'required', 'preserved']),
        ('DotNetProve.Core.InstructionStream::Argument', ['LoopArgument'], ['required', 'preserved']),
        ('DotNetProve.Core.InstructionStream::Local', ['LoopLocal'], ['required', 'preserved']),
        ('DotNetProve.Core.InstructionStream::BadSlot', ['DeclaredSlot'], ['required', 'preserved']),
        ('DotNetProve.Core.InstructionStream::ArgumentCount', ['ParameterSlot'], ['required', 'preserved']),
        ('DotNetProve.Core.ExecutionRules::ParameterIndex', ['ParameterSlot'], ['required', 'preserved']),
        ('DotNetProve.Core.InstructionStream::ArgumentWindow', ['CallInputs'], ['preserved', 'required']),
        ('DotNetProve.Core.InstructionStream::Receiver', ['CallInputs'], ['preserved', 'required', 'preserved']),
        ('DotNetProve.Core.InstructionStream::Receiver', ['StackReceiver'], ['preserved', 'preserved', 'required']),
        ('DotNetProve.Core.InstructionStream::ImplicitInt', ['MutationLiteral'], ['required', 'preserved']),
        # The two exact parts of the result already clear bits above target.
        ('DotNetProve.Core.ConstantBits::ResizeWord', ['WordResize'], ['preserved', 'required', 'required']),
        # The exact backwards stack effect already implies the bounds.
        ('DotNetProve.Core.ControlFlow::PreviousDepth', ['OperandDepth'], ['required', 'preserved']),
        # Exact member bits, coverage placement and transition count
        # already imply the respective secondary guarantees.
        ('DotNetProve.Core.HistoryChecks::Member', ['HistoryMember'], ['required', 'preserved']),
        ('DotNetProve.Core.HistoryChecks::SourceCover', ['HistoryCover'], ['required', 'preserved']),
        ('DotNetProve.Core.HistoryChecks::TransitionChecks', ['HistoryWitness'], ['required', 'preserved']),
        # The exact budgets and magnitudes imply the corresponding bounds.
        ('DotNetProve.Core.QueryPlan::LocalSeconds', ['LocalBudget'], ['required', 'preserved', 'required']),
        ('DotNetProve.Core.QueryPlan::MillisecondBudget', ['SearchBudget'], ['preserved', 'required']),
        ('DotNetProve.Core.QueryPlan::ReplaySeconds', ['SearchBudget'], ['preserved', 'preserved', 'required']),
        ('DotNetProve.Core.QueryRules::Magnitude', ['SmallInterval'], ['preserved', 'required']),
        ('DotNetProve.Core.QueryRules::TrialBudget', ['DecimalTrial'], ['required', 'preserved']),
        # The exact choices imply the redundant index and mask bounds.
        ('DotNetProve.Core.ScheduleSteps::FirstLocal', ['LocalPriority'], ['preserved', 'required']),
        ('DotNetProve.Core.WaitGraph::Enter', ['MonitorOwner'], ['required', 'preserved']),
        ('DotNetProve.Core.WaitGraph::Release', ['MonitorOwner', 'MonitorRelease'], ['required', 'preserved']),
        ('DotNetProve.Core.WaitGraph::GateIndex', ['MonitorStack'], ['required', 'preserved']),
        ('DotNetProve.Core.WorkerDispatch::AtomicField', ['AtomicOperands'], ['required', 'required', 'preserved']),
        ('DotNetProve.Core.WorkerDispatch::Candidates', ['RunnableSibling'], ['required', 'preserved', 'required']),
        ('DotNetProve.Core.WorkerDispatch::Defer', ['WakeConflict'], ['required', 'preserved']),
        # The exact flag effects already imply that using an owner never clears a bit.
        ('DotNetProve.Core.OwnershipRules::AfterOwnerUse', ['EndViews'], ['preserved', 'required', 'required', 'required']),
    ]:
        if target not in mixed:
            mixed[target] = report(sys.argv[2], '--only', target, contracts=True)
        result = mixed[target]
        for width in (32, 64):
            for caller in callers:
                effects = [c['status'] for row in result['contracts'] if row['width'] == width
                           for c in row['callers'] if c['caller'].startswith(f'CallerProofs::{caller}(')]
                assert effects == expected, (target, caller, width, effects)
        print(f'ok   {target} has the expected effect on each caller at both widths')

    for target, caller, clauses in [
        ('DotNetProve.Core.OwnershipRules::OriginBit', 'CallerProofs::OriginSlots', 2),
        ('DotNetProve.Core.OwnershipRules::CanTakeExclusive', 'CallerProofs::ExclusiveTransfer', 1),
        ('DotNetProve.Core.OwnershipRules::CanAttach', 'CallerProofs::AttachField', 1),
        ('DotNetProve.Core.OwnershipRules::EndLoan', 'CallerProofs::EndViews', 2),
        ('DotNetProve.Core.OwnershipRules::WithinBorrowSources', 'CallerProofs::SpanSources', 1),
        ('DotNetProve.Core.OwnershipRules::JoinFieldFacts', 'CallerProofs::FieldJoin', 3),
        ('DotNetProve.Core.OwnershipRules::SingleRoot', 'CallerProofs::OriginSlots', 1),
        ('DotNetProve.Core.OwnershipRules::DisjointRanges', 'CallerProofs::SliceOverlap', 1),
        ('DotNetProve.Core.OwnershipRules::MatchesSpan', 'CallerProofs::SpanSources', 1),
        ('DotNetProve.Core.OwnershipRules::SliceStart', 'CallerProofs::SliceOverlap', 1),
        ('DotNetProve.Core.OwnershipRules::LeavesIteration', 'CallerProofs::IterationLoan', 1),
        ('DotNetProve.Core.OwnershipRules::AfterStorageChange', 'CallerProofs::EndViews', 2),
        ('DotNetProve.Core.OwnershipRules::SharedProjection', 'CallerProofs::RemovedOwnership', 3),
        ('DotNetProve.Core.OwnershipRules::MeetTableFacts', 'CallerProofs::ReturnedTable', 4),
        ('DotNetProve.Core.OwnershipRules::RemovedElement', 'CallerProofs::RemovedOwnership', 3),
        ('DotNetProve.Core.ScalarLayout::AbsoluteInteger', 'CallerProofs::AbsoluteMagnitude', 1),
        ('DotNetProve.Core.ConstantBits::FoldZero', 'CallerProofs::ZeroOperand', 4),
        ('DotNetProve.Core.ConstantEvaluator::Shift', 'CallerProofs::ShiftBit', 2),
        ('DotNetProve.Core.InstructionSemantics::ShiftOperator', 'CallerProofs::ShiftBit', 1),
        ('DotNetProve.Core.InstructionSemantics::BinaryOperator', 'CallerProofs::ZeroOperand', 1),
        ('DotNetProve.Core.InstructionSemantics::BinaryOperator', 'CallerProofs::BitwiseInstruction', 1),
        ('DotNetProve.Core.InstructionSemantics::BinaryOperator', 'CallerProofs::DivisionGuards', 1),
        ('DotNetProve.Core.InstructionSemantics::DivisionChecks', 'CallerProofs::DivisionGuards', 1),
        ('DotNetProve.Core.InstructionSemantics::CheckedOperator', 'CallerProofs::CheckedInstruction', 1),
        ('DotNetProve.Core.InstructionSemantics::CheckedSigned', 'CallerProofs::CheckedInstruction', 1),
        ('DotNetProve.Core.InstructionSemantics::ComparisonOperator', 'CallerProofs::ComparisonInstruction', 1),
        ('DotNetProve.Core.WordOperations::Bitwise', 'CallerProofs::BitwiseInstruction', 1),
        ('DotNetProve.Core.WordOperations::DivideWords', 'CallerProofs::ZeroDividend', 1),
        ('DotNetProve.Core.TableRules::CountLimit', 'CallerProofs::MissingKeyBudget', 1),
        ('DotNetProve.Core.TableRules::SupportedSlot', 'CallerProofs::TableSlots', 1),
        ('DotNetProve.Core.TableRules::ValidSignature', 'CallerProofs::TableReceiver', 1),
        ('DotNetProve.Core.TableRules::KeyOperation', 'CallerProofs::TableOperands', 1),
        ('DotNetProve.Core.TableRules::KeyOperation', 'CallerProofs::TableAllocation', 1),
        ('DotNetProve.Core.TableRules::MayAllocate', 'CallerProofs::TableAllocation', 1),
        ('DotNetProve.Core.TableRules::ReportsChange', 'CallerProofs::TableWrite', 1),
        ('DotNetProve.Core.ByteRanges::InitializerToken', 'CallerProofs::InitializerHandles', 1),
        ('DotNetProve.Core.ByteRanges::StaticData', 'CallerProofs::InitializerStorage', 1),
        ('DotNetProve.Core.ByteRanges::Blob', 'CallerProofs::InitializerBlob', 1),
        ('DotNetProve.Core.ByteRanges::CanRead', 'CallerProofs::InitializerWindow', 1),
        ('DotNetProve.Core.ByteRanges::InBounds', 'CallerProofs::InitializerWindow', 1),
        ('DotNetProve.Core.ByteRanges::InBounds', 'CallerProofs::MemoryWindow', 1),
        ('DotNetProve.Core.ByteRanges::KnownBytes', 'CallerProofs::ScaledRegion', 2),
        ('DotNetProve.Core.WordOperations::Compare', 'CallerProofs::MemoryWindow', 1),
        ('DotNetProve.Core.MemoryRanges::DecimalOverlap', 'CallerProofs::DecimalStore', 1),
        ('DotNetProve.Core.StorageLayout::SameSpan', 'CallerProofs::TextSlice', 1),
        ('DotNetProve.Core.StorageLimits::ConcatLimit', 'CallerProofs::ConcatCapacity', 1),
        ('DotNetProve.Core.ProofRules::ChecksAt', 'CallerProofs::InlineChecks', 2),
        ('DotNetProve.Core.ProofRules::Obligation', 'CallerProofs::PendingObligation', 3),
        ('DotNetProve.Core.ProofRules::ConcreteMachine', 'CallerProofs::ConcreteTrace', 1),
        ('DotNetProve.Core.ProofRules::LoopContext', 'CallerProofs::InductionEntry', 1),
        ('DotNetProve.Core.ProofRules::Redundant', 'CallerProofs::RedundantGuard', 1),
        ('DotNetProve.Core.ProofRules::ErrorDiagnostic', 'CallerProofs::CoverageSeverity', 1),
        ('DotNetProve.Core.ProofRules::WorkerCount', 'CallerProofs::ProofWave', 2),
        ('DotNetProve.Core.EvidenceRules::SmallInputs', 'CallerProofs::SmallWitness', 1),
        ('DotNetProve.Core.EvidenceRules::SimpleWord', 'CallerProofs::SmallWitness', 1),
        ('DotNetProve.Core.EvidenceRules::PreferSmall', 'CallerProofs::SmallWitness', 1),
        ('DotNetProve.Core.EvidenceRules::Duplicate', 'CallerProofs::RepeatedFailure', 1),
        ('DotNetProve.Core.EvidenceRules::Explain', 'CallerProofs::RepeatedFailure', 1),
        ('DotNetProve.Core.CandidateRules::Comparison', 'CallerProofs::MethodCandidate', 1),
        ('DotNetProve.Core.CandidateRules::Scalar', 'CallerProofs::CandidateSignature', 1),
        ('DotNetProve.Core.SuggestionRules::ArithmeticSymbol', 'CallerProofs::ArithmeticCandidate', 1),
        ('DotNetProve.Core.CandidateRules::Target', 'CallerProofs::MethodCandidate', 1),
        ('DotNetProve.Core.CandidateRules::InputType', 'CallerProofs::CandidateSignature', 1),
        ('DotNetProve.Core.CandidateRules::ResultType', 'CallerProofs::CandidateSignature', 1),
        ('DotNetProve.Core.CandidateRules::ObserveArithmetic', 'CallerProofs::ArithmeticCandidate', 1),
        ('DotNetProve.Core.ExecutionRules::CheckMeasure', 'CallerProofs::InductionEntry', 1),
        ('DotNetProve.Core.ExecutionRules::ObserveConstant', 'CallerProofs::EntryConstants', 1),
        ('DotNetProve.Core.ExecutionRules::TraceArithmetic', 'CallerProofs::ArithmeticCandidate', 1),
        ('DotNetProve.Core.ExecutionRules::TraceComparison', 'CallerProofs::ComparisonTrace', 1),
        ('DotNetProve.Core.ExecutionRules::NullReference', 'CallerProofs::ReferenceOperands', 1),
        ('DotNetProve.Core.ExecutionRules::ReferenceCollection', 'CallerProofs::ReferenceOperands', 1),
        ('DotNetProve.Core.OverflowMath::ExactArithmeticWidth', 'CallerProofs::ProductPrecision', 1),
        ('DotNetProve.Core.ExecutionRules::UnsignedFloatWidth', 'CallerProofs::UnsignedPrecision', 1),
        ('DotNetProve.Core.ExecutionRules::KeepStackAddress', 'CallerProofs::NativeStackBase', 1),
        ('DotNetProve.Core.WaitGraph::CycleStart', 'CallerProofs::DeadlockTrace', 3),
        ('DotNetProve.Core.WaitGraph::FirstCycle', 'CallerProofs::SelectedCycle', 1),
        ('DotNetProve.Core.WaitGraph::CanCycle', 'CallerProofs::CycleSearch', 1),
        ('DotNetProve.Core.WaitGraph::BlockingOwner', 'CallerProofs::MonitorOwner', 1),
        ('DotNetProve.Core.WaitGraph::BlockingOwner', 'CallerProofs::MonitorRelease', 1),
        ('DotNetProve.Core.WorkerDispatch::Independent', 'CallerProofs::SharedBytes', 1),
        ('DotNetProve.Core.ScheduleSteps::LocalInstruction', 'CallerProofs::LocalPriority', 1),
        ('DotNetProve.Core.ScheduleSteps::CrossesEntry', 'CallerProofs::WorkerEntry', 1),
        ('DotNetProve.Core.ScheduleSteps::ForkSetup', 'CallerProofs::WorkerEntry', 1),
        ('DotNetProve.Core.WorkerDispatch::ExitRegion', 'CallerProofs::ReleaseOnLeave', 1),
        ('DotNetProve.Core.WorkerDispatch::Updated', 'CallerProofs::AtomicResult', 1),
        ('DotNetProve.Core.WorkerRules::SpecSignature', 'CallerProofs::WorkerSignature', 1),
        ('DotNetProve.Core.WorkerDispatch::Synchronization', 'CallerProofs::WorkerSignature', 1),
        ('DotNetProve.Core.WorkerRules::InlineWorker', 'CallerProofs::WorkerBody', 1),
        ('DotNetProve.Core.WorkerRules::WorkerCall', 'CallerProofs::WorkerBody', 1),
        ('DotNetProve.Core.WorkerDispatch::WorkerResult', 'CallerProofs::WorkerBody', 1),
        ('DotNetProve.Core.WorkerDispatch::WorkerResult', 'CallerProofs::WorkerJoin', 1),
        ('DotNetProve.Core.ScheduleSteps::CopyResults', 'CallerProofs::WorkerJoin', 1),
        ('DotNetProve.Core.ScheduleSteps::BuilderReady', 'CallerProofs::BuilderAction', 1),
        ('DotNetProve.Core.WorkerRules::Complete', 'CallerProofs::ScheduleEvidence', 1),
        ('DotNetProve.Core.WorkerRules::ConcreteExecution', 'CallerProofs::ScheduleEvidence', 1),
        ('DotNetProve.Core.QueryPlan::KeepLocal', 'CallerProofs::PartialEvidence', 1),
        ('DotNetProve.Core.QueryPlan::ModelStep', 'CallerProofs::ModelBoundary', 2),
        ('DotNetProve.Core.QueryPlan::ReadCache', 'CallerProofs::CacheRecords', 1),
        ('DotNetProve.Core.QueryPlan::Recheck', 'CallerProofs::PartialEvidence', 1),
        ('DotNetProve.Core.QueryRules::CanRefine', 'CallerProofs::PartialEvidence', 1),
        ('DotNetProve.Core.QueryRules::NegativeBound', 'CallerProofs::SmallInterval', 2),
        ('DotNetProve.Core.QueryRules::TrialWitness', 'CallerProofs::PartialEvidence', 1),
        ('DotNetProve.Core.SolverProtocol::CanPersist', 'CallerProofs::CacheModes', 1),
        ('DotNetProve.Core.SolverProtocol::CanRemember', 'CallerProofs::CacheModes', 1),
        ('DotNetProve.Core.SolverProtocol::InMemory', 'CallerProofs::CacheModes', 1),
        ('DotNetProve.Core.SolverProtocol::MissingModelAllowed', 'CallerProofs::ModelRequest', 1),
        ('DotNetProve.Core.SolverProtocol::MissingWitness', 'CallerProofs::ModelRequest', 1),
        ('DotNetProve.Core.SolverProtocol::ModelLine', 'CallerProofs::ModelContinuation', 1),
        ('DotNetProve.Core.SolverProtocol::ProtocolError', 'CallerProofs::ModelContinuation', 1),
        ('DotNetProve.Core.SolverProtocol::ReadModel', 'CallerProofs::ModelRequest', 1),
        ('DotNetProve.Core.SolverRules::CleanExit', 'CallerProofs::SolverExit', 2),
        ('DotNetProve.Core.SolverRules::LocalInstances', 'CallerProofs::LocalEligibility', 1),
        ('DotNetProve.Core.InstructionEffects::ContractWrite', 'CallerProofs::ClauseMemory', 1),
        ('DotNetProve.Core.InstructionEffects::ContractWrite', 'CallerProofs::ReadOnlyExpression', 1),
        ('DotNetProve.Core.InstructionEffects::DroppedOrThrown', 'CallerProofs::ClauseExit', 1),
        ('DotNetProve.Core.InstructionEffects::DroppedOrThrown', 'CallerProofs::ReadOnlyExpression', 1),
        ('DotNetProve.Core.InstructionEffects::InstanceField', 'CallerProofs::FieldAccess', 1),
        ('DotNetProve.Core.InstructionEffects::InstanceField', 'CallerProofs::CaptureReceiver', 1),
        ('DotNetProve.Core.InstructionEffects::InstanceField', 'CallerProofs::ClauseMemory', 1),
        ('DotNetProve.Core.InstructionEffects::MethodPointer', 'CallerProofs::MethodOperands', 1),
        ('DotNetProve.Core.InstructionEffects::ReferencesMethod', 'CallerProofs::MethodOperands', 1),
        ('DotNetProve.Core.IlRules::CallPushes', 'CallerProofs::StatementResult', 1),
        ('DotNetProve.Core.InstructionEffects::InteriorAddress', 'CallerProofs::FieldAccess', 1),
        ('DotNetProve.Core.InstructionEffects::FieldMutation', 'CallerProofs::FieldAccess', 1),
        ('DotNetProve.Core.InstructionEffects::RecoversCapture', 'CallerProofs::CaptureReceiver', 1),
        ('DotNetProve.Core.IlRules::ConsumesReceiver', 'CallerProofs::CaptureReceiver', 1),
        ('DotNetProve.Core.InstructionEffects::ReadsThroughPointer', 'CallerProofs::ClauseMemory', 1),
        ('DotNetProve.Core.InstructionEffects::FinallyTransfer', 'CallerProofs::ClauseExit', 1),
        ('DotNetProve.Core.InstructionEffects::MayUseComparer', 'CallerProofs::ComparerAccess', 1),
        ('DotNetProve.Core.IlRules::AnnotationInstruction', 'CallerProofs::ReadOnlyExpression', 1),
        ('DotNetProve.Core.IlRules::OldValueInstruction', 'CallerProofs::ReadOnlyExpression', 1),
        ('DotNetProve.Core.IlRules::PredicateInstruction', 'CallerProofs::ReadOnlyExpression', 1),
        ('DotNetProve.Core.InstructionEffects::FoldControl', 'CallerProofs::FoldOperations', 1),
        ('DotNetProve.Core.IlRules::CheckedArithmetic', 'CallerProofs::FoldOperations', 1),
        ('DotNetProve.Core.IlRules::InductionInstruction', 'CallerProofs::FoldOperations', 1),
        ('DotNetProve.Core.InstructionEffects::AsyncSetup', 'CallerProofs::AwaitSlots', 1),
        ('DotNetProve.Core.InstructionEffects::AwaitSpill', 'CallerProofs::AwaitSlots', 1),
        ('DotNetProve.Core.ScheduleSteps::AwaiterAddress', 'CallerProofs::AwaitAddresses', 1),
        ('DotNetProve.Core.ScheduleSteps::SpillTarget', 'CallerProofs::AwaitAddresses', 1),
        ('DotNetProve.Core.MachineRules::Spec', 'CallerProofs::HistorySignature', 1),
        ('DotNetProve.Core.MachineRules::AttributeShape', 'CallerProofs::HistorySignature', 1),
        ('DotNetProve.Core.HistoryChecks::Predicate', 'CallerProofs::HistorySignature', 1),
        ('DotNetProve.Core.MachineRules::CandidateTransition', 'CallerProofs::HistoryMethods', 1),
        ('DotNetProve.Core.MachineRules::Transition', 'CallerProofs::HistoryMethods', 1),
        ('DotNetProve.Core.MachineRules::Initializer', 'CallerProofs::HistoryMethods', 1),
        ('DotNetProve.Core.HistoryChecks::CompatibleContracts', 'CallerProofs::HistoryContracts', 1),
        ('DotNetProve.Core.MachineRules::ImmutableRecord', 'CallerProofs::HistoryRecord', 1),
        ('DotNetProve.Core.MachineRules::NeedsMembership', 'CallerProofs::HistoryRecord', 1),
        ('DotNetProve.Core.HistoryChecks::FieldAllowed', 'CallerProofs::HistorySlice', 1),
        ('DotNetProve.Core.HistoryChecks::FieldLow', 'CallerProofs::HistorySlice', 1),
        ('DotNetProve.Core.HistoryChecks::ValidInitial', 'CallerProofs::HistoryInitial', 1),
        ('DotNetProve.Core.HistoryChecks::Successor', 'CallerProofs::HistoryInitial', 3),
        ('DotNetProve.Core.HistoryChecks::IncludeCommand', 'CallerProofs::HistoryWitness', 1),
        ('DotNetProve.Core.MachineRules::MatchesCommand', 'CallerProofs::HistoryObserved', 1),
        ('DotNetProve.Core.MachineRules::SeenAfter', 'CallerProofs::HistoryObserved', 1),
        ('DotNetProve.Core.MachineRules::RelevantPath', 'CallerProofs::HistoryPath', 1),
        ('DotNetProve.Core.MachineRules::CheckPartition', 'CallerProofs::HistoryCover', 1),
        ('DotNetProve.Core.HistoryChecks::CanRefine', 'CallerProofs::HistoryRefinement', 1),
        ('DotNetProve.Core.HistoryChecks::RefinementProgress', 'CallerProofs::HistoryRefinement', 1),
        ('DotNetProve.Core.BlockRules::Ends', 'CallerProofs::ContractStatement', 1),
        ('DotNetProve.Core.BlockRules::Statement', 'CallerProofs::ContractStatement', 1),
        ('DotNetProve.Core.BlockRules::TailCandidate', 'CallerProofs::ContractReturn', 1),
        ('DotNetProve.Core.ControlFlow::ReturnsToContract', 'CallerProofs::ContractReturn', 1),
        ('DotNetProve.Core.ControlFlow::CrossesClause', 'CallerProofs::ClauseJump', 1),
        ('DotNetProve.Core.BlockRules::LocalAccess', 'CallerProofs::ClauseLocal', 1),
        ('DotNetProve.Core.ControlFlow::EscapesClause', 'CallerProofs::ClauseLocal', 1),
        ('DotNetProve.Core.ControlFlow::BranchInOperand', 'CallerProofs::OldValueEdges', 1),
        ('DotNetProve.Core.ControlFlow::SkipsEvaluation', 'CallerProofs::OldValueEdges', 1),
        ('DotNetProve.Core.BlockRules::Resume', 'CallerProofs::ResumeClause', 2),
        ('DotNetProve.Core.BlockRules::Cut', 'CallerProofs::LoopCut', 1),
        ('DotNetProve.Core.BlockRules::RangeEntry', 'CallerProofs::LoopCut', 1),
        ('DotNetProve.Core.BlockRules::SeparateTest', 'CallerProofs::LoopCut', 1),
        ('DotNetProve.Core.BlockRules::Inside', 'CallerProofs::NestedBody', 1),
        ('DotNetProve.Core.ControlFlow::OverlapsParent', 'CallerProofs::NestedBody', 1),
        ('DotNetProve.Core.ControlFlow::EntersLoop', 'CallerProofs::LoopEntry', 1),
        ('DotNetProve.Core.ControlFlow::BypassesTest', 'CallerProofs::LoopEntry', 1),
        ('DotNetProve.Core.ControlFlow::CrossesAnnotation', 'CallerProofs::AnnotationEdge', 1),
        ('DotNetProve.Core.ControlFlow::LoopBackEdge', 'CallerProofs::LoopClosure', 1),
        ('DotNetProve.Core.ControlFlow::ExtraBackEdge', 'CallerProofs::LoopClosure', 1),
        ('DotNetProve.Core.BlockRules::LocalSlot', 'CallerProofs::TestWindow', 1),
        ('DotNetProve.Core.BlockRules::Window', 'CallerProofs::TestWindow', 1),
        ('DotNetProve.Core.BlockRules::TestEdge', 'CallerProofs::TestWindow', 1),
        ('DotNetProve.Core.ControlFlow::ObservesTestLocal', 'CallerProofs::TestLocal', 1),
        ('DotNetProve.Core.BlockRules::CacheWindow', 'CallerProofs::PredicateWindow', 1),
        ('DotNetProve.Core.ControlFlow::ScanBackEdge', 'CallerProofs::ScanEdge', 1),
        ('DotNetProve.Core.ControlFlow::InvalidContinuation', 'CallerProofs::ScanContinuation', 1),
        ('DotNetProve.Core.ControlFlow::OverwritesScan', 'CallerProofs::ScanStore', 1),
        ('DotNetProve.Core.BlockRules::BranchTest', 'CallerProofs::BranchOperands', 3),
        ('DotNetProve.Core.SymbolicRules::FoldAnd', 'CallerProofs::AndValue', 4),
        ('DotNetProve.Core.SymbolicRules::FoldOr', 'CallerProofs::OrValue', 4),
        ('DotNetProve.Core.SymbolicRules::JoinViews', 'CallerProofs::JoinedViews', 3),
        ('DotNetProve.Core.SymbolicRules::JoinStringIds', 'CallerProofs::StringIdentity', 1),
        ('DotNetProve.Core.SymbolicRules::JoinObjectIds', 'CallerProofs::ObjectIdentity', 1),
        ('DotNetProve.Core.SymbolicRules::CompareById', 'CallerProofs::IdentityComparison', 1),
        ('DotNetProve.Core.SymbolicRules::ReuseScalar', 'CallerProofs::ScalarReuse', 1),
        ('DotNetProve.Core.ExecutionRules::ScalarComparison', 'CallerProofs::ScalarOperands', 1),
        ('DotNetProve.Core.SymbolicRules::ComparableLocations', 'CallerProofs::LocationComparison', 1),
        ('DotNetProve.Core.SymbolicRules::LogicalOrdering', 'CallerProofs::LocationComparison', 1),
        ('DotNetProve.Core.SymbolicRules::PointerArithmetic', 'CallerProofs::PointerOperands', 5),
        ('DotNetProve.Core.WordOperations::AddOrSubtract', 'CallerProofs::OffsetRoundTrip', 1),
        ('DotNetProve.Core.WordOperations::WrapOffset', 'CallerProofs::OffsetRoundTrip', 1),
        ('DotNetProve.Core.SymbolicRules::NarrowPlan', 'CallerProofs::ConversionPlan', 3),
        ('DotNetProve.Core.SymbolicRules::CanResizeWord', 'CallerProofs::WordResize', 1),
        ('DotNetProve.Core.InstructionStream::TableEnd', 'CallerProofs::SwitchTable', 2),
        ('DotNetProve.Core.InstructionStream::MissingEnd', 'CallerProofs::MethodEnd', 1),
        ('DotNetProve.Core.IlOperands::FallsOffEnd', 'CallerProofs::MethodEnd', 1),
        ('DotNetProve.Core.InstructionStream::FoldTarget', 'CallerProofs::FoldEdge', 1),
        ('DotNetProve.Core.InstructionStream::ValidTarget', 'CallerProofs::FoldEdge', 1),
        ('DotNetProve.Core.InstructionStream::LocalBytes', 'CallerProofs::LoopLocal', 1),
        ('DotNetProve.Core.InstructionStream::LocalAction', 'CallerProofs::LoopLocal', 3),
        ('DotNetProve.Core.InstructionEffects::SlotAddress', 'CallerProofs::LoopLocal', 1),
        ('DotNetProve.Core.InstructionEffects::ChangesArgument', 'CallerProofs::LoopArgument', 1),
        ('DotNetProve.Core.IlRules::PlainLoad', 'CallerProofs::LoopArgument', 1),
        ('DotNetProve.Core.IlOperands::SignatureMatches', 'CallerProofs::ParameterSlot', 1),
        ('DotNetProve.Core.InstructionEffects::CallSite', 'CallerProofs::CallInputs', 1),
        ('DotNetProve.Core.InstructionEffects::IntegerLiteral', 'CallerProofs::MutationLiteral', 1),
        ('DotNetProve.Core.NumericCalls::DecimalInput', 'CallerProofs::DecimalSource', 3),
        ('DotNetProve.Core.NumericCalls::ConvertDecimal', 'CallerProofs::DecimalSource', 1),
        ('DotNetProve.Core.NumericCalls::DecimalMaximum', 'CallerProofs::IntegerEndpoints', 1),
        ('DotNetProve.Core.NumericCalls::FloatLimit', 'CallerProofs::FloatCastRange', 1),
        ('DotNetProve.Core.NumericCalls::ConversionWidth', 'CallerProofs::FloatCastRange', 1),
        ('DotNetProve.Core.NumericCalls::RoundOverload', 'CallerProofs::RoundDigits', 1),
        ('DotNetProve.Core.NumericModel::DecimalPower', 'CallerProofs::RoundDigits', 2),
        ('DotNetProve.Core.NumericCalls::NumericType', 'CallerProofs::MathOperands', 1),
        ('DotNetProve.Core.NumericCalls::MathTarget', 'CallerProofs::MathOperands', 1),
        ('DotNetProve.Core.NumericCalls::Arguments', 'CallerProofs::MathOperands', 1),
        ('DotNetProve.Core.NumericCalls::DecimalTest', 'CallerProofs::NumericPredicates', 1),
        ('DotNetProve.Core.NumericCalls::FloatTest', 'CallerProofs::NumericPredicates', 1),
        ('DotNetProve.Core.NumericCalls::FloatWidth', 'CallerProofs::FloatOperands', 1),
        ('DotNetProve.Core.NumericCalls::Promote', 'CallerProofs::FloatOperands', 1),
        ('DotNetProve.Core.FloatRules::ValidOperands', 'CallerProofs::FloatOperands', 1),
        ('DotNetProve.Core.FloatRules::ConversionOperator', 'CallerProofs::HalfConversion', 1),
        ('DotNetProve.Core.FloatRules::ConversionOpcode', 'CallerProofs::HalfConversion', 2),
        ('DotNetProve.Core.NumericModel::QuietNaNMask', 'CallerProofs::FloatSign', 1),
        ('DotNetProve.Core.NumericCalls::FloatBinary', 'CallerProofs::BinaryDispatch', 1),
        ('DotNetProve.Core.NumericCalls::Arithmetic', 'CallerProofs::BinaryDispatch', 1),
        ('DotNetProve.Core.NumericModel::DecimalDivisor', 'CallerProofs::BinaryDispatch', 1),
        ('DotNetProve.Core.NumericModel::FloatRelation', 'CallerProofs::UnorderedPair', 1),
        ('DotNetProve.Core.NumericCalls::NegateRelation', 'CallerProofs::UnorderedPair', 1),
        ('DotNetProve.Core.PrimitiveRules::Integral', 'CallerProofs::CandidateSignature', 1),
        ('DotNetProve.Core.PrimitiveRules::FixedBytes', 'CallerProofs::CandidateSignature', 1),
        ('DotNetProve.Core.PrimitiveRules::Scalar', 'CallerProofs::IntegerSlot', 1),
        ('DotNetProve.Core.IlRules::SignedLoad', 'CallerProofs::IntegerLoad', 1),
        ('DotNetProve.Core.IlRules::TypedLoad', 'CallerProofs::IntegerLoad', 1),
        ('DotNetProve.Core.IlRules::StoreBytes', 'CallerProofs::StoreFootprint', 1),
        ('DotNetProve.Core.OverflowMath::StackView', 'CallerProofs::IntegerLoad', 2),
        ('DotNetProve.Core.ScalarLayout::CompatibleStore', 'CallerProofs::StoreEvidence', 1),
        ('DotNetProve.Core.OverflowMath::StoreView', 'CallerProofs::StoreEvidence', 3),
        ('DotNetProve.Core.ScalarLayout::ViewOf', 'CallerProofs::ArithmeticChecks', 1),
        ('DotNetProve.Core.IntegerConversions::CheckedUnsignedSource', 'CallerProofs::CheckedCastPair', 1),
        ('DotNetProve.Core.IntegerConversions::SignedTarget', 'CallerProofs::CheckedCastPair', 1),
        ('DotNetProve.Core.IntegerConversions::StackBits', 'CallerProofs::CheckedCastPair', 1),
        ('DotNetProve.Core.SymbolicRules::CheckTruncation', 'CallerProofs::NarrowingCheck', 1),
        ('DotNetProve.Core.StorageLayout::RowBytes', 'CallerProofs::RecordStorage', 1),
        ('DotNetProve.Core.StorageLayout::SequenceStride', 'CallerProofs::RecordStorage', 1),
        ('DotNetProve.Core.NumericModel::PackedArray', 'CallerProofs::PackedRows', 1),
        ('DotNetProve.Core.StorageLayout::ArrayLimit', 'CallerProofs::ArrayCapacity', 3),
        ('DotNetProve.Core.StorageLayout::InputGrowthLimit', 'CallerProofs::ReferenceGrowth', 4),
        ('DotNetProve.Core.StorageLayout::TrackAllocation', 'CallerProofs::ArrayTracking', 1),
        ('DotNetProve.Core.StorageLayout::SharedEmpty', 'CallerProofs::ArrayTracking', 1),
        ('DotNetProve.Core.StorageLayout::TrackUse', 'CallerProofs::LiveRead', 1),
        ('DotNetProve.Core.StorageLayout::LaterAllocation', 'CallerProofs::LiveRead', 1),
        ('DotNetProve.Core.StorageLayout::ArrayCopyElement', 'CallerProofs::ScalarCopy', 1),
        ('DotNetProve.Core.StorageLayout::CopyFits', 'CallerProofs::IntegerInitializer', 1),
        ('DotNetProve.Core.InitializerRules::IntegerBytes', 'CallerProofs::IntegerInitializer', 1),
        ('DotNetProve.Core.InitializerRules::DataField', 'CallerProofs::BlobInitializer', 1),
        ('DotNetProve.Core.InitializerRules::PackedSize', 'CallerProofs::BlobInitializer', 1),
        ('DotNetProve.Core.TextMemory::Octet', 'CallerProofs::LiteralUnit', 1),
        ('DotNetProve.Core.TextMemory::Decode', 'CallerProofs::LiteralUnit', 1),
        ('DotNetProve.Core.TextMemory::Offset', 'CallerProofs::LiteralPosition', 1),
        ('DotNetProve.Core.TextMemory::Prefix', 'CallerProofs::WitnessPrefix', 2),
        ('DotNetProve.Core.TextMemory::DisplayBytes', 'CallerProofs::CharSpanPreview', 1),
        ('DotNetProve.Core.TextMemory::UserString', 'CallerProofs::LiteralHandle', 1),
        ('DotNetProve.Core.NumericModel::StoreWidth', 'CallerProofs::StoreByteFits', 2),
        ('DotNetProve.Core.ByteRanges::ByteHigh', 'CallerProofs::StoreByteFits', 1),
        ('DotNetProve.Core.ByteRanges::Bits', 'CallerProofs::RecordStorage', 1),
        ('DotNetProve.Core.WorkerRules::AtomicOperation', 'CallerProofs::KnownOperation', 9),
        ('DotNetProve.Core.OutcomePolicy::VerifiedAt', 'CallerProofs::DependencyEvidence', 1),
        ('DotNetProve.Core.OutcomePolicy::UncertainComparison', 'CallerProofs::ObligationOutcome', 1),
        ('DotNetProve.Core.OutcomePolicy::Expected', 'CallerProofs::FailureExpectation', 1),
        ('DotNetProve.Core.OutcomePolicy::ReasonMatches', 'CallerProofs::FailureExpectation', 1),
        ('DotNetProve.Core.OutcomePolicy::Missing', 'CallerProofs::RunOutcome', 1),
        ('DotNetProve.Core.OutcomePolicy::Success', 'CallerProofs::RunOutcome', 1),
        ('DotNetProve.Core.OutcomePolicy::ChangedDependencies', 'CallerProofs::RecursiveEvidence', 1),
        ('DotNetProve.Core.ProofRules::CanInfer', 'CallerProofs::InferenceMode', 1),
        ('DotNetProve.Core.ProofRules::CanInfer', 'CallerProofs::FailureEvidence', 1),
        ('DotNetProve.Core.ProofRules::ExpectedFailure', 'CallerProofs::FailureEvidence', 1),
        ('DotNetProve.Core.OutcomePolicy::Explain', 'CallerProofs::InferenceMode', 1),
        ('DotNetProve.Core.OutcomePolicy::Infer', 'CallerProofs::InferenceMode', 1),
        ('DotNetProve.Core.SuggestionRules::Eligible', 'CallerProofs::InferencePaths', 1),
        ('DotNetProve.Core.SuggestionRules::SimpleTheory', 'CallerProofs::InferencePaths', 1),
        ('DotNetProve.Core.SuggestionRules::CanPost', 'CallerProofs::ResultExpression', 1),
        ('DotNetProve.Core.SuggestionRules::Reserved', 'CallerProofs::ResultExpression', 1),
        ('DotNetProve.Core.SuggestionRules::LengthThreshold', 'CallerProofs::LengthGuard', 1),
        ('DotNetProve.Core.SuggestionRules::SignedConstant', 'CallerProofs::LengthGuard', 1),
        ('DotNetProve.Core.SuggestionRules::ArithmeticSymbol', 'CallerProofs::WidenedExpression', 1),
        ('DotNetProve.Core.SuggestionRules::WideGuard', 'CallerProofs::WidenedExpression', 1),
        ('DotNetProve.Core.SuggestionRules::GuardSet', 'CallerProofs::MinimizedGuard', 1),
        ('DotNetProve.Core.SuggestionRules::ValidDomain', 'CallerProofs::MinimizedGuard', 1),
        ('DotNetProve.Core.SuggestionRules::PostIndex', 'CallerProofs::CandidateAnswers', 1),
        ('DotNetProve.Core.SuggestionRules::ExcludedCaller', 'CallerProofs::GuardCaller', 1),
        ('DotNetProve.Core.SuggestionRules::Verified', 'CallerProofs::GuardCaller', 1),
        ('DotNetProve.Core.SuggestionRules::WithholdGuard', 'CallerProofs::GuardCaller', 1),
        ('DotNetProve.Core.SuggestionRules::NeedsHints', 'CallerProofs::FinalWidth', 1),
        ('DotNetProve.Core.SuggestionRules::SameSuggestion', 'CallerProofs::FinalWidth', 1),
        ('DotNetProve.Core.SuggestionRules::Change', 'CallerProofs::SuggestionReport', 1),
        ('DotNetProve.Core.SuggestionRules::ReportMethod', 'CallerProofs::SuggestionReport', 1),
        ('DotNetProve.Core.OutcomePolicy::Status', 'CallerProofs::ReportedOutcome', 8),
        ('DotNetProve.Core.OutcomePolicy::EditorProof', 'CallerProofs::ReportedOutcome', 1),
        ('DotNetProve.Core.OutcomePolicy::ConditionalCoverage', 'CallerProofs::CoverageEvidence', 1),
        ('DotNetProve.Core.OutcomePolicy::NeedsUnconditional', 'CallerProofs::UnconditionalPolicy', 1),
        ('DotNetProve.Core.ProofRules::BlocksCaller', 'CallerProofs::DependencyEvidence', 1),
        ('DotNetProve.Core.MachineRules::WitnessKind', 'CallerProofs::KnownWitnessPart', 4),
        ('DotNetProve.Core.SolverProtocol::Coverage', 'CallerProofs::KnownReachability', 3),
        ('DotNetProve.Core.QueryPlan::Complete', 'CallerProofs::BatchDisposition', 3),
        ('DotNetProve.Core.QueryPlan::ProductLimit', 'CallerProofs::ProductCeiling', 1),
        ('DotNetProve.Core.QueryPlan::TryMemory', 'CallerProofs::CacheEvidence', 1),
        ('DotNetProve.Core.TimeRules::IsTimeType', 'CallerProofs::TimeStorage', 1),
        ('DotNetProve.Core.TimeRules::Comparison', 'CallerProofs::TimeDispatch', 1),
        ('DotNetProve.Core.ScalarLayout::OrderOperator', 'CallerProofs::TimeDispatch', 5),
        ('DotNetProve.Core.ScalarLayout::OrderOperator', 'CallerProofs::BinaryDispatch', 5),
        ('DotNetProve.Core.TypeNames::FrameworkReference', 'CallerProofs::FrameworkFacade', 1),
        ('DotNetProve.Core.SolverRules::CacheMatch', 'CallerProofs::CacheEvidence', 1),
    ]:
        result = report(sys.argv[2], '--only', target, code=0, contracts=True)
        rows = result['contracts']
        assert Counter(r['width'] for r in rows) == {32: clauses, 64: clauses}, rows
        for row in rows:
            assert any(c['caller'].startswith(caller + '(') and c['status'] == 'required'
                       for c in row['callers']), row
        print(f'ok   {caller} needs every guarantee of {target} at both widths')

    # Parser trials recheck quantified invariants over strings and arrays.
    for target, code, callers in [
        ('World::GenericArgsAt', 0, {'OpenTypeBoundary': ['required', 'required']}),
        ('DotNetProve.Core.TypeNames::StartsName', 0, {'GenericArgsAt': ['required']}),
        ('World::SplitArgs', 1, {'TypeArgumentSlots': ['preserved', 'required']}),
        ('World::ArgumentEnd', 0, {'ArgumentBoundary': ['required'] * 3,
                                   'SplitArgs': ['required', 'preserved', 'preserved']}),
    ]:
        result = report(sys.argv[2], '--only', target, code=code, contracts=True, timeout=300)
        for width in (32, 64):
            for name, expected in callers.items():
                effects = [c for row in result['contracts'] if row['width'] == width
                           for c in row['callers'] if c['caller'].startswith(f'World::{name}(')]
                assert [c['status'] for c in effects] == expected, (target, width, effects)
                assert all('(under invariant)' not in c['message'] for c in effects), effects
        print(f'ok   {target} has the expected effect on parser callers at both widths')
