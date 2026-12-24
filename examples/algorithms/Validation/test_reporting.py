"""Exercise deadline reporting without waiting for real solver timeouts."""
import json
import signal
import subprocess
import unittest
from unittest.mock import patch

import evaluate
from reporting import outcome, unresolved, verdict


class ReportingTests(unittest.TestCase):
    def setUp(self):
        output = patch('evaluate.print')
        output.start()
        self.addCleanup(output.stop)
        self.finished = dict(width=32, status='proved')
        self.expired = dict(width=64, status='skipped', profile=dict(budgetExpired=True),
                            message='budget ended')

    @patch('evaluate.subprocess.Popen')
    def test_budget_keeps_finished_width(self, start):
        proc = start.return_value
        proc.returncode = 1
        proc.communicate.return_value = (json.dumps(dict(checks=[self.expired, self.finished])), '')
        row = evaluate.run(('Release', 'Test'))
        command = start.call_args.args[0]
        budget = int(command[command.index('--budget') + 1])
        self.assertTrue(0 < budget < proc.communicate.call_args.kwargs['timeout'] * 1000)
        self.assertEqual(verdict(row), 'proved / budget expired')
        self.assertIn('budget ended', '\n'.join(unresolved([row])))
        proc.terminate.assert_not_called()

    @patch('evaluate.subprocess.Popen')
    def test_wall_timeout_keeps_flushed_width(self, start):
        proc = start.return_value
        proc.communicate.side_effect = [subprocess.TimeoutExpired('dotnet', 1),
                                        (json.dumps(dict(partial=True, checks=[self.finished])), '')]
        row = evaluate.run(('Release', 'Test'))
        proc.terminate.assert_called_once()
        self.assertEqual(verdict(row), 'proved / missing (wall timeout)')

    @patch('evaluate.os.killpg')
    @patch('evaluate.subprocess.Popen')
    def test_unresponsive_process(self, start, kill):
        proc = start.return_value
        timeout = subprocess.TimeoutExpired('dotnet', 1)
        proc.communicate.side_effect = [timeout, timeout, ('{"checks":[', '')]
        row = evaluate.run(('Release', 'Test'))
        kill.assert_called_once_with(proc.pid, signal.SIGKILL)
        self.assertEqual(verdict(row), 'missing / missing (wall timeout)')

    def test_loop_limit_is_not_a_counterexample(self):
        limit = dict(message='a loop still runs after 160 rounds at M when a = 200 items',
                     answer='sat', underInvariant=False)
        check = dict(status='refuted', width=32, problems=[limit])
        row = dict(case='M', config='Mutant', checks=[check], error=None)
        self.assertEqual(verdict(row), 'unroll limit / missing')
        self.assertIn('160 rounds', '\n'.join(unresolved([row])))
        check['problems'].append(dict(message='returns false', answer='sat', underInvariant=False))
        self.assertEqual(outcome(check), 'refuted')
        check['problems'][1]['underInvariant'] = True
        self.assertEqual(outcome(check), 'unconfirmed')

    def test_unconfirmed_failure_is_not_scored(self):
        self.assertEqual(outcome(dict(status='refuted', problems=[])), 'unconfirmed')
        problem = dict(message='returns false', answer='unknown', underInvariant=False)
        self.assertEqual(outcome(dict(status='refuted', problems=[problem])), 'unconfirmed')

    def test_other_skips_and_unknown_stay_distinct(self):
        checks = [dict(width=32, status='skipped', message='unsupported A|B'),
                  dict(width=64, status='unknown', message='solver unknown')]
        row = dict(case='Test', config='Release', checks=checks, error=None)
        self.assertEqual(verdict(row), 'skipped / unknown')
        self.assertIn(r'unsupported A\|B', '\n'.join(unresolved([row])))


if __name__ == '__main__':
    unittest.main()
