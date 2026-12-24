"""Exercise the benchmark's acceptance criteria without invoking the solver."""
import hashlib
import json
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import prepare
import run
from score import assess, report


def check(width, status='proved', name='FirstNegative', **kwargs):
    return dict(width=width, method='Check'+name, status=status, assembly='Transfer',
                diagnostics=[], assumptions=[], opaqueAssumptions=None, expectedFailure=False,
                problems=[], **kwargs)


def failure(message='returns false', **kwargs):
    return dict(dict(message=message, answer='sat', underInvariant=False), **kwargs)


def measure(*checks, config='Release', name='FirstNegative', error=None):
    return assess(dict(config=config, case=name, checks=checks, error=error))


class Scores(unittest.TestCase):
    def test_both_widths_required(self):
        a, b = check(32), check(64)
        self.assertEqual(measure(b, a)[0], 'proved')
        self.assertEqual(measure(a)[0], 'incomplete')
        self.assertEqual(measure(b, b)[1], ['missing', 'duplicate'])
        self.assertEqual(measure(a, b, error='wall timeout')[0], 'incomplete')

    def test_unexpected_proof_even_on_one_width(self):
        self.assertTrue(measure(check(64), config='FaultB', error='wall timeout')[3])
        expired = check(32, 'skipped', profile=dict(budgetExpired=True))
        status, labels, _, conflict = measure(check(64), expired, config='FaultA')
        self.assertEqual((status, labels, conflict), ('split', ['budget expired', 'proved'], True))

    def test_check_identity_and_assumptions(self):
        for key, value in [('method', 'CheckOther'), ('assembly', 'Other'), ('expectedFailure', True),
                           ('diagnostics', ['warning']), ('assumptions', ['x']), ('opaqueAssumptions', ['y'])]:
            a = check(32)
            a[key] = value
            self.assertEqual(measure(a, check(64))[1][0], 'inspect')

    def test_only_reachable_failure_counts(self):
        a = check(32, 'refuted')
        limit = failure('a loop still runs after 160 rounds')
        for problems in [[], [limit], [failure(underInvariant=True)], [failure(answer='unknown')]]:
            a['problems'] = problems
            self.assertFalse(measure(a)[3])
            self.assertNotEqual(measure(a, config='FaultB')[1][0], 'refuted')
        a['problems'] = [limit, failure()]
        self.assertTrue(measure(a)[3])
        self.assertEqual(measure(a, dict(a, width=64), config='FaultB')[0], 'refuted')

    def test_node_refutations_require_a_shape(self):
        for name, witness in [('DropLast', 'chain of length 2: wrong tail'),
                              ('FoldOuter', 'root 1, child IDs [2,0,0]')]:
            a = check(32, 'refuted', name)
            for message, label in [('node induction: wrong tail', 'unconfirmed'), (witness, 'refuted')]:
                a['problems'] = [failure(message)]
                self.assertEqual(measure(a, name=name, config='FaultA')[1][0], label)

    def test_unfinished_run(self):
        with tempfile.TemporaryDirectory() as d:
            out = Path(d)
            (out/'in-progress').touch()
            with self.assertRaisesRegex(ValueError, 'interrupted'):
                report(out)
            (out/'in-progress').unlink()
            (out/'environment.json').write_text('{}')
            (out/'verdicts.json').write_text('[]')
            with self.assertRaisesRegex(ValueError, 'measurement set'):
                report(out)


class Generation(unittest.TestCase):
    def test_frozen_sources(self):
        hashes = json.loads((prepare.root/'baseline.json').read_text())['sources']
        with tempfile.TemporaryDirectory() as d:
            folder = Path(d)
            for name, expected in hashes.items():
                if name.startswith('obj/'):
                    continue
                source = (prepare.root/name).read_text()
                self.assertEqual(hashlib.sha256(source.encode()).hexdigest(), expected, name)
                if name in ('Algorithms.cs', 'Proof.cs'):
                    (folder/name).write_text(source)
            with patch.object(prepare, 'root', folder):
                prepare.generate()
                for config in prepare.configs[1:]:
                    name = 'obj/'+config+'.cs'
                    self.assertEqual(hashlib.sha256((folder/name).read_text().encode()).hexdigest(),
                                     hashes[name], name)


class RuntimeControls(unittest.TestCase):
    @patch('run.save')
    @patch('run.subprocess.run')
    @patch('run.subprocess.check_output')
    def test_stall_needs_handshake_and_timeout(self, output, process, save):
        output.return_value = json.dumps({n: dict(Cases=1, Failures=1, First='x')
                                          for n in run.cases if n not in run.stalls})
        with self.assertRaisesRegex(RuntimeError, 'unchanged cursor'):
            run.replay('FaultB')
        process.side_effect = subprocess.TimeoutExpired([], 2)
        with self.assertRaisesRegex(RuntimeError, 'handshake'):
            run.replay('FaultB')
        process.side_effect = subprocess.TimeoutExpired([], 2, output=b'ready\n')
        run.replay('FaultB')
        data = save.call_args.args[1]
        for n in run.stalls:
            self.assertTrue(data[n]['stalled'])
            self.assertEqual(data[n]['Failures'], 0)

    @patch('run.subprocess.check_output')
    def test_surviving_mutation_and_failing_original(self, output):
        for config in ('Release', 'FaultA'):
            output.return_value = json.dumps({n: dict(Cases=1, Failures=int(config == 'Release'))
                                              for n in run.cases})
            with self.assertRaises(ValueError):
                run.replay(config)


if __name__ == '__main__':
    unittest.main()
