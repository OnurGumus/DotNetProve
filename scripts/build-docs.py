#!/usr/bin/env python3
"""Stage the repository guides for FsLiveDocs, then index and check the site."""
import html
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path
from textwrap import dedent
from urllib.parse import urlsplit

ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / 'docs'
CONTENT = ROOT / '.livedocs/content'
OUTPUT = ROOT / 'output'
CONFIG = json.loads((ROOT / '.livedocs/config.json').read_text(encoding='utf-8'))

# Sections that moved out of long pages. Links to the old headings still arrive
# at the original page, which forwards them. Keep entries for published URLs.
MOVED = json.loads((DOCS / 'content/moved.json').read_text(encoding='utf-8'))
MOVED.update(json.loads((DOCS / 'content/leetcode-moved.json').read_text(encoding='utf-8')))

# Use the study plan as the one ordered list of individual lessons.
LESSONS = ['leetcode/' + name for name in re.findall(
    r'\[Proved\]\(([a-z0-9-]+)\.md\)', (DOCS / 'leetcode/study-plan.md').read_text(encoding='utf-8'))]
if len(LESSONS) != 75 or len(set(LESSONS)) != 75:
    raise SystemExit('Expected 75 distinct LeetCode walkthroughs in the study plan')
path_links = re.findall(r'\]\(([a-z0-9-]+)\.md\)', (DOCS / 'leetcode/learning-path.md').read_text())
if sorted('leetcode/' + page for page in path_links if page != 'study-plan') != sorted(LESSONS):
    raise SystemExit('Each LeetCode walkthrough must occur once in the learning path')
review_links = re.findall(r'^\| \[[^\]]+\]\(([a-z0-9-]+)\.md\) \|',
                          (DOCS / 'leetcode/proof-independence.md').read_text(encoding='utf-8'), re.M)
if sorted('leetcode/' + page for page in review_links) != sorted(LESSONS):
    raise SystemExit('Each LeetCode walkthrough must occur once in the proof review')
EXAMPLES = json.loads((ROOT / 'examples/algorithms/lessons.json').read_text(encoding='utf-8'))
if set(EXAMPLES) != {p.parent.name for p in (ROOT / 'examples/algorithms').glob('*/Proof.fs')}:
    raise SystemExit('The bundled examples must match the paired proof projects')
LEETCODE_GUIDES = ['leetcode/index', 'leetcode/learning-path', 'leetcode/study-plan',
                   'leetcode/proof-independence', 'leetcode/proof-steps',
                   'leetcode/rounding-ratios', 'leetcode/prover-gaps']
LEETCODE_TOPICS = ['leetcode/arrays-and-strings', 'leetcode/two-pointers',
                   'leetcode/windows-and-prefix-sums', 'leetcode/hash-maps-and-sets',
                   'leetcode/nodes-tries-and-choices']

# Published URLs stay independent of the navigation groups.
SECTIONS = {
    'get-started': ['get-started/index', '../vscode/README'],
    'concepts': ['concepts/index', 'concepts/proof-results', 'proofs', 'self-verification'],
    'how-to': [
        'how-to/index', 'how-to/cli-cookbook', 'how-to/troubleshooting',
        'how-to/amounts-and-limits', 'how-to/filters-and-updates', 'how-to/protect-the-original',
        'how-to/rules-and-races', 'how-to/loops-and-sorting', 'how-to/borrowing',
        'how-to/check-rounding', 'how-to/check-withdrawals',
        'how-to/check-income', 'how-to/check-raise', 'how-to/check-beneficiaries',
        'how-to/check-hashset', 'how-to/check-ownership', 'how-to/borrow-spans',
        'how-to/borrow-lists', 'how-to/borrow-dictionary-values', 'how-to/borrow-sets', 'how-to/iteration-borrows',
        'how-to/own-queue-items', 'how-to/borrow-fsharp-collections',
        'how-to/check-managers', 'how-to/check-computation-expressions',
        'how-to/check-substitution', 'how-to/check-order-history', 'how-to/check-reservations',
        'how-to/prove-a-loop', 'how-to/preserve-duplicates',
        'specs', 'business-rules', 'concurrency', 'examples',
    ],
    'topics': [
        'topics/outside-code',
        'topics/recursion', 'topics/loops', 'topics/arrays', 'topics/totals', 'topics/list-pipelines',
        'topics/state-machines', 'topics/workflow-invariants', 'topics/workflow-identities',
        'topics/decision-tables', 'topics/exceptions', 'topics/integer-overflow', 'topics/side-effects',
        'topics/type-contracts', 'topics/compare-implementations', 'topics/discover-contracts',
        'topics/assumptions', 'topics/spec-strength', 'topics/ownership-transfers', 'topics/arena-lifetimes',
        'topics/linked-lists', 'topics/binary-trees', 'topics/prefix-sets-and-grids',
        'topics/replay', 'topics/trusted-contracts', 'topics/shims', 'topics/review-branch',
    ],
    'leetcode': [*LEETCODE_GUIDES, *LEETCODE_TOPICS, *LESSONS],
    'agents': ['agents/index', 'agents/codex', 'agents/claude-code', 'agents/prompts'],
    'reference': [
        'reference/index', 'cli', 'reference/reports', 'mcp', 'support',
        'reference/objects', 'reference/arrays-and-spans', 'reference/collections',
        'reference/linked-structures', 'reference/fsharp', 'reference/fsharp-lists',
        'reference/text-and-numbers', 'reference/types-and-nullability',
    ],
}


# Short guides published together on one page. The first file supplies the
# introduction and the rest follow as chapters. Each source stays a separate
# file for GitHub readers and check-doc-snippets.py. Its old URL and headings
# forward to the combined page.
CHAPTERS = {
    'get-started/index': ['tutorial/index', 'tutorial/find-the-overflow', 'tutorial/fix-the-counter',
                          'tutorial/write-a-spec'],
    'concepts/index': ['concepts/proof-results', 'proofs'],
    'agents/index': ['agents/codex', 'agents/claude-code', 'agents/prompts'],
    'how-to/amounts-and-limits': ['how-to/check-rounding', 'how-to/check-withdrawals'],
    'how-to/filters-and-updates': ['how-to/check-income', 'how-to/check-raise', 'how-to/check-beneficiaries'],
    'how-to/protect-the-original': ['how-to/check-ownership', 'how-to/check-hashset'],
    'how-to/rules-and-races': ['how-to/check-computation-expressions', 'how-to/check-managers',
                               'how-to/check-order-history', 'how-to/check-reservations'],
    'how-to/loops-and-sorting': ['how-to/prove-a-loop', 'how-to/preserve-duplicates'],
    'how-to/borrowing': ['how-to/borrow-spans', 'how-to/borrow-lists', 'how-to/borrow-dictionary-values',
                         'how-to/borrow-sets', 'how-to/iteration-borrows', 'how-to/own-queue-items',
                         'how-to/borrow-fsharp-collections'],
    'topics/type-contracts': ['how-to/check-substitution'],
    'topics/outside-code': ['topics/assumptions', 'topics/trusted-contracts', 'topics/shims'],

}
PARENT = {chapter: page for page, chapters in CHAPTERS.items() for chapter in chapters}


def source_path(name):
    return (DOCS / (name + '.md')).resolve()


def slug_of(heading):
    text = re.sub(r'\[([^]]*)\]\([^)]*\)', r'\1', heading).lower()
    # FsLiveDocs starts an ID at the first letter, so "643. Maximum" has no number.
    return re.sub(r'^[^a-z]+', '', re.sub(r'[^\w -]', '', text).strip().replace(' ', '-'))


def headings(body, change):
    """Apply change to each Markdown heading and leave fenced code alone."""
    fence = None
    lines = body.split('\n')
    for i, line in enumerate(lines):
        mark = re.match(r'\s*(`{3,})', line)
        if mark and fence is None:
            fence = mark[1]
        elif mark and line.strip() == fence:
            fence = None
        elif fence is None and (match := re.match(r'(#+) (.*)', line)):
            lines[i] = change(match[1], match[2])
    return '\n'.join(lines)


def check_language_pairs(source, body):
    """The tab widget pairs the two code blocks closest to each marker."""
    blocks = re.findall(r'^```(\w+)|^(<div class="fs-alt"></div>)', body, re.M)
    paired = set()
    for i, (_, marker) in enumerate(blocks):
        if not marker:
            continue
        if (i == 0 or i + 1 == len(blocks) or
                (blocks[i - 1][0], blocks[i + 1][0]) not in [('csharp', 'fsharp'), ('diff', 'diff')]):
            raise SystemExit(f'{source}: language tabs need adjacent C#/F# examples or two diffs')
        if i - 1 in paired:
            raise SystemExit(f'{source}: a code block cannot belong to two tab groups')
        paired.update((i - 1, i + 1))
    if source.parent.name == 'topics':
        for i, (language, _) in enumerate(blocks):
            if language in ('csharp', 'fsharp', 'diff') and i not in paired:
                raise SystemExit(f'{source}: unpaired {language} example at position {i + 1}')


def read_chapter(name):
    body = source_path(name).read_text(encoding='utf-8')
    parent = Path(PARENT[name]).name
    if name == 'tutorial/index':
        body = body[body.index('## Set up a scratch project'):]
    else:
        body = headings(body, lambda level, text: f'#{level} {text}')
    # Only the repository reader needs the links between separate files.
    body = re.sub(r'\n\[[^\n]+ →\]\([^)]+\)\s*$', '', body)
    body = re.sub(r'( · )?\[Study plan\]\(study-plan\.md\)\s*$', '', body)
    body = body.replace(f'Before you start, read the [setup and terms]({parent}.md#before-you-start).\n\n', '')
    return body.strip()


def lesson_source(name, body):
    """Show actual compiled sources side by side. Keep supporting lemmas in the linked files."""
    source = re.search(r'algorithms/(\w+)/Proof\.cs', body)
    checked = re.search(r'^- \*\*Claim\*\* \((.*?)\): ', body, re.M)
    targets = re.findall(r'`(\w+)`', checked[1]) if checked else []
    if not source or not targets or body.count('<!-- paired source -->') != 1:
        raise SystemExit(f'{name}: specify a proof file, main claim and source position')
    project = source[1]
    folder = ROOT / 'examples/algorithms' / project
    commands = re.findall(r'^dotnet prove example .+$', body, re.M)
    if commands != [f'dotnet prove example {project}', f'dotnet prove example {project} --mistake']:
        raise SystemExit(f'{name}: expected the original and mistake commands for {project}')

    def code(filename):
        # The linked files retain the XML documentation. Show the code and
        # inline explanations here, without repeating the lesson's introduction.
        original = (folder / filename).read_text(encoding='utf-8')
        return re.sub(r'^[ \t]*///.*\n', '', original, flags=re.M).strip()

    proofs = {lang: code(f'Proof.{lang}') for lang in ('cs', 'fs')}

    def claim(lang, method):
        # Select a top-level spec including its annotations. The next declaration
        # or comment at the same indentation ends the excerpt.
        text = proofs[lang]
        if lang == 'cs':
            pattern = rf'^    \[Prove\b[^\n]*\n    static (?:bool|void) {method}\b.*?(?=^    [a-zA-Z/\[]|^}}|\Z)'
        else:
            pattern = rf'^\[<Prove\b[^\n]*\nlet (?:rec )?{method}\b.*?(?=^\S|\Z)'
        result = re.search(pattern, text, re.S | re.M)
        if not result or (lang == 'cs' and not result[0].rstrip().endswith(('}', ';'))):
            raise SystemExit(f'{name}: missing or incomplete {lang} claim {method}')
        return dedent(result[0].rstrip())

    def pair(label, cs, fs, opened=''):
        return (f'<details class="lesson-source"{opened}>\n<summary>{label}</summary>\n\n'
                f'```csharp\n{cs}\n```\n\n<div class="fs-alt"></div>\n\n'
                f'```fsharp no-check reason="Built in examples/algorithms/FSharp with the linked source files"\n'
                f'{fs}\n```\n\n</details>')

    solution = pair('Read the solution', code('Trie.cs' if project == 'Trie' else 'Solution.cs'),
                    code('Solution.fs'))
    primary = pair('Read the main proof', *('\n\n'.join(claim(lang, m) for m in targets)
                                           for lang in ('cs', 'fs')), opened=' open')
    methods = re.findall(r'\[Prove\b[^\]]*\]\s+static (?:void|bool) (\w+)\(', proofs['cs'])
    twins = re.findall(r'\[<Prove\b[^>]*>\]\s+let (?:rec )?(\w+)\b', proofs['fs'])
    if methods != EXAMPLES[project]['proofs'] or sorted(twins) != sorted(methods):
        raise SystemExit(f'{name}: bundled checks must match both proof files')
    supporting = [m for m in methods if m not in targets]
    if supporting:
        names = ', '.join(f'`{m}`' for m in supporting)
        primary += f'\n\nThe proof files also contain supporting checks: {names}.'
    return body.replace('<!-- paired source -->', solution + '\n\n' + primary)


def read_page(name):
    """Return each source file of a page with its text, and the new ID of each repeated heading."""
    body = source_path(name).read_text(encoding='utf-8')
    if name in LESSONS:
        body = lesson_source(name, body)
    if name == 'get-started/index':
        body = body.split('## Try a first proof')[0] + '<a id="try-a-first-proof"></a>\n<a id="tutorial"></a>\n'
    parts = {name: body, **{chapter: read_chapter(chapter) for chapter in CHAPTERS.get(name, [])}}
    seen = []
    for text in parts.values():
        headings(text, lambda level, title: seen.append(slug_of(title)) or '')
    anchors = {}
    for chapter in CHAPTERS.get(name, []):
        stem = 'set-up-a-scratch-project' if chapter == 'tutorial/index' else Path(chapter).name
        anchors[chapter] = {'': stem}
        first = True

        def anchor(level, title):
            nonlocal first
            slug, ids = slug_of(title), []
            if first and slug != stem:
                ids.append(stem)
            first = False
            if seen.count(slug) > 1:
                anchors[chapter][slug] = f'{stem}-{slug}'
                ids.append(f'{stem}-{slug}')
            marks = ''.join(f'<a class="chapter" id="{i}"></a>' for i in ids)
            return (marks + '\n\n' if marks else '') + f'{level} {title}'

        parts[chapter] = headings(parts[chapter], anchor)
    return parts, anchors


def old_url(name):
    section = next((s for s, names in SECTIONS.items() if name in names), None)
    return f'{section}/{Path(name).name}.html' if section else name + '.html'


def redirects(anchors):
    """Where each retired page and its headings went, as URLs from the site root."""
    result = {'topics/index.html': {'': 'how-to/index.html'}}
    for name, ids in anchors.items():
        result[old_url(name)] = {old: f'{old_url(PARENT[name])}#{new}' for old, new in ids.items()}
    for page, targets in MOVED.items():
        entry = result.setdefault(page, {})
        for heading, target in targets.items():
            url, _, fragment = target.removeprefix('../').partition('#')
            moved = result.get(url, {}) if url != page else {}
            if '' in moved:
                target = moved.get(fragment) or moved[''].partition('#')[0] + '#' + fragment
                entry[heading] = target
            else:
                entry[heading] = target.removeprefix('../')
    return result


def write_redirects(forward):
    for old, targets in forward.items():
        if '' not in targets:
            continue
        path = OUTPUT / old
        path.parent.mkdir(parents=True, exist_ok=True)
        href = '../' + targets['']
        known = {heading: '../' + target for heading, target in targets.items() if heading}
        # Keep ?lang=fsharp and any more specific section in an old bookmark.
        path.write_text(f'''<!doctype html><html lang="en"><head><meta charset="utf-8">
<title>DotNetProve</title>
<script>
const heading = decodeURIComponent(location.hash.slice(1));
const known = {json.dumps(known)};
const to = new URL(known[heading] ?? "{href}", location.href);
to.search = location.search;
if (heading && !known[heading]) to.hash = heading;
location.replace(to.href);
</script>
<meta http-equiv="refresh" content="0;url={href}">
</head><body><a href="{href}">Continue to the guide</a></body></html>''', encoding='utf-8')


def navigation(pages):
    # Group by reader intent, independently of stable URLs. The first link
    # under a heading in each directory places that article in the sidebar.
    titles = {name: (DOCS / (name + '.md')).read_text(encoding='utf-8').splitlines()[0][2:]
              for names in SECTIONS.values() for name in names}
    titles.update({'get-started/index': 'Your first proof', '../vscode/README': 'VS Code',
                   'topics/loops': 'Loop invariants and termination',
                   'how-to/index': 'Find a guide', 'leetcode/index': 'Problems and study plan',
                   'concepts/index': 'Concepts and results',
                   'agents/index': 'Set up an agent and prompts', 'reference/index': 'Reference overview'})

    chapters = {source_path(name): source_path(page) for name, page in PARENT.items()}

    def groups(index, sections, exclude):
        source = DOCS / (index + '.md')
        remaining = {name for section in sections for name in SECTIONS[section]} - exclude - PARENT.keys()
        sources = {(DOCS / (name + '.md')).resolve(): name for name in remaining}
        result = {}
        for part in source.read_text(encoding='utf-8').split('\n## ')[1:]:
            heading, _, content = part.partition('\n')
            for link in re.findall(r'\]\(([^)#]+\.md)(?:#[^)]*)?\)', content):
                path = (source.parent / link).resolve()
                name = sources.pop(chapters.get(path, path), None)
                if name:
                    result.setdefault(heading, []).append(name)
        if sources:
            raise SystemExit(f'Link these pages from {index}: {list(sources.values())}')
        return result

    sections = {
        'get-started': ['get-started/index', '../vscode/README', 'concepts/index'],
        'how-to': ['how-to/index', *groups('how-to/index', ['how-to', 'topics'], {'how-to/index'}).items()],
        'leetcode': [*LEETCODE_GUIDES, ('Topic guides', LEETCODE_TOPICS),
                     *groups('leetcode/study-plan', ['leetcode'], set(LEETCODE_GUIDES + LEETCODE_TOPICS)).items()],
        'agents': ['agents/index'],
        'reference': [*SECTIONS['reference'], 'self-verification'],
    }
    labels = {item['href'].split('/')[0]: item['label'] for item in CONFIG['navigation']}
    routes = {}

    def item(name, section, heading=None):
        group, slug, *_ = pages[(DOCS / (name + '.md')).resolve()]
        url = f'{group}/{slug}.html'
        if url in routes:
            raise SystemExit(f'Duplicate navigation entry for {url}')
        routes[url] = (section, labels[section], heading)
        return (f'<li data-sidebar-item="true"><a href="@root@{url}" '
                f'class="py-2 px-4 hover:bg-base-300 rounded-lg block text-sm">{html.escape(titles[name])}</a></li>')

    def folder(title, children, key=''):
        return (f'<li data-sidebar-item="true"><details class="group"{key}>'
                f'<summary class="py-2 px-4 font-semibold text-sm">{html.escape(title)}</summary>'
                f'<ul class="menu menu-sm p-0 ml-2 border-l border-base-300">{children}</ul></details></li>')

    sidebar = ''
    for section, entries in sections.items():
        children = ''
        for entry in entries:
            if isinstance(entry, str):
                children += item(entry, section)
            else:
                title, names = entry
                links = ''.join(item(name, section, title) for name in names)
                children += links if len(names) == 1 else folder(title, links)
        sidebar += folder(labels[section], children, f' data-docs-group="{section}"')
    return sidebar, routes


def run(*args):
    subprocess.run(args, cwd=ROOT, check=True)


def prepare():
    # Numeric prefixes control staging order and disappear from published URLs.
    pages = {}
    for number, (section, names) in enumerate(SECTIONS.items(), 1):
        for order, name in enumerate(names):
            if name in PARENT:
                continue
            source = source_path(name)
            slug = 'vscode' if name == '../vscode/README' else source.stem
            pages[source] = (section, slug, number, order)
    chapters = {source_path(name): name for name in PARENT}
    topics = source_path('topics/index')
    missing = {p.resolve() for p in DOCS.rglob('*.md')} - pages.keys() - chapters.keys() - {topics}
    if missing:
        names = ', '.join(sorted(str(p.relative_to(DOCS)) for p in missing))
        raise SystemExit(f'Add these guides to SECTIONS before publishing: {names}')
    if CONTENT.exists():
        shutil.rmtree(CONTENT)
    contents = {source: read_page(next(name for names in SECTIONS.values() for name in names
                                       if source_path(name) == source)) for source in pages}
    anchors = {name: ids for _, found in contents.values() for name, ids in found.items()}

    def relink(body, source, page):
        def link(match):
            url = urlsplit(match[1])
            if url.scheme or url.netloc:
                return match[0]
            target = (source.parent / url.path).resolve() if url.path else source
            if target in chapters:
                ids = anchors[chapters[target]]
                url = url._replace(fragment=ids.get(url.fragment, url.fragment))
                target = source_path(PARENT[chapters[target]])
            elif target == topics:
                target = source_path('how-to/index')
            if target in pages:
                group, slug, *_ = pages[target]
                href = '' if target == page and url.fragment else f'../{group}/{slug}.html'
            elif target.parent == DOCS / 'images':
                href = '../images/' + target.name
            else:
                if not target.is_file():
                    raise SystemExit(f'{source.name}: missing file {url.path}')
                href = f"{CONFIG['repoUrl']}/blob/main/{target.relative_to(ROOT).as_posix()}"
            return '](' + url._replace(path=href).geturl() + ')'

        return re.sub(r'\]\(([^)\s]+)\)', link, body)

    expected = []
    for source, (section, slug, number, order) in pages.items():
        parts, _ = contents[source]
        title = next(iter(parts.values())).splitlines()[0].removeprefix('# ')
        body = '\n\n'.join(relink(text.strip(), source_path(name), source) for name, text in parts.items()) + '\n'
        check_language_pairs(source, body)
        # FsLiveDocs keeps the dot in .NET heading IDs. GitHub drops it.
        body = body.replace('#install-as-a-net-tool', '#install-as-a.net-tool')
        # Single-line replacement contracts in the editor guide and tutorial
        # live inside a method. check-doc-snippets.py builds the tutorial edits.
        body = re.sub(r'```fsharp(?=\nContract\.)',
                      '```fsharp no-check reason="Replacement line inside a method"', body)
        # Each example is its own compilation unit. Several define a type named Status.
        body = re.sub(r'```fsharp$', '```fsharp isolated', body, flags=re.M)
        filename = 'index.md' if slug == 'index' else f'{order:03d}-{slug}.md'
        target = CONTENT / f'{number * 100 + 50:03d}-{section}' / filename
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(f'---\ntitle: {title}\n---\n\n{body}', encoding='utf-8')
        expected.append(f'{section}/{slug}.html')
    sidebar, routes = navigation(pages)
    if set(expected) != routes.keys():
        raise SystemExit(f'Check the sidebar entries for {set(expected) ^ routes.keys()}')
    return sidebar, routes, redirects(anchors)


# FsLiveDocs 0.7.3 drops <see> references from framework XML in F# tooltips
# and flattens examples into the description. Keep framework hover help short.
TOOLTIP_TEXT = {
    'Assert: bool -> unit': (
        'This condition must be true whenever execution reaches this line. '
        'If DotNetProve finds an input that makes it false, it reports that input.'),
    'Ensures: bool -> unit': (
        'The method must satisfy this condition whenever it returns normally. '
        'Callers can rely on it.'),
    'ForAll: int * int * System.Predicate<int> -> bool': (
        'Checks the predicate for every index from the first bound up to, '
        'but excluding, the second bound.'),
    "OldValue: 'T -> 'T": 'The value of the expression when the method was called.',
    'ReferenceEquals: obj * obj -> bool': (
        'Returns true when both arguments refer to the same object or both are null.'),
    'System.Threading.Tasks.Task`1': 'An asynchronous operation that produces a value on success.',
    'float': 'A double-precision floating-point number (System.Double).',
    'Sin: float -> float': 'Returns the sine of an angle measured in radians.',
    'Tan: float -> float': 'Returns the tangent of an angle measured in radians.',
    'Sum: unit -> int': 'Adds the integers in the sequence using checked arithmetic.',
    'char': 'A UTF-16 code unit (System.Char).',
    "Count: System.Func<'TSource,bool> -> int": 'Counts elements that satisfy the predicate.',
    'Count: int': 'The number of elements in the collection.',
    'Enqueue: int * int -> unit': 'Adds a pair of integers to the back of the queue.',
    'Dequeue: unit -> int * int': 'Removes and returns the first pair. Throws if the queue is empty.',
    'TryGetValue: int * byref<int> -> bool': (
        'Looks up an integer key. Returns true if found and writes the value to the output argument.'),
    'Copy: Array * Array * int -> unit': (
        'Copies the requested number of elements from the start of one array to the start of another.'),
    'Return: byte array * bool -> unit': (
        'Returns a rented byte array to its pool. Pass true to clear the contents before reuse.'),
    'Requires: bool -> unit': 'Callers must satisfy this condition before calling the method.',
    "Result: unit -> 'T": 'The value the method returns. Use it in an Ensures condition.',
    'MinValue: int': 'The smallest signed 32-bit integer (−2,147,483,648).',
    'MaxValue: int': 'The largest signed 32-bit integer (2,147,483,647).',
    'int': 'A signed 32-bit integer (System.Int32).',
    'int64': 'A signed 64-bit integer (System.Int64).',
    'uint64': 'An unsigned 64-bit integer (System.UInt64).',
    'bool': 'A Boolean value, either true or false (System.Boolean).',
    'decimal': 'A decimal number (System.Decimal).',
    'string': 'An immutable sequence of UTF-16 code units (System.String).',
    'obj': 'The F# name for System.Object.',
    'byte': 'An unsigned 8-bit integer (System.Byte).',
    'System.Nullable`1': 'Holds a value of the underlying type or no value.',
    'HasValue: bool': 'True when the nullable value is present, including when it is zero.',
    'GetValueOrDefault: unit -> int': 'Returns the stored integer, or zero if it is missing.',
    'ThrowIfNullOrEmpty: string * string -> unit': (
        'Throws if the first argument is null or empty. The second argument names the parameter.'),
    'System.ReadOnlySpan`1': 'A read-only view over a contiguous region of memory.',
    'Slice: int * int -> ReadOnlySpan<int>': (
        'Returns a read-only slice starting at the given index with the requested length.'),
    "AsSpan: Collections.Generic.List<'T> -> Span<'T>": (
        "Returns a span over the list's current storage. Adding or removing items leaves it stale."),
    'GetEnumerator: unit -> ReadOnlySpan`1.Enumerator<int>': 'Creates a cursor over the read-only span.',
    'GetEnumerator: unit -> Span`1.Enumerator<int>': 'Creates a cursor over the span.',
    'MoveNext: unit -> bool': 'Advances the cursor. Returns false when there are no more elements.',
    'Remove: int -> bool': 'Removes the entry if present and returns whether it was removed.',
    'Clear: unit -> unit': 'Removes all items from the collection.',
    'Enqueue: byte array -> unit': 'Adds a buffer to the end of the queue.',
    'Dequeue: unit -> byte array': 'Removes and returns the first buffer. Throws if the queue is empty.',
    'Peek: unit -> byte array': 'Returns the next buffer without removing it. Throws if the collection is empty.',
    'Contains: int -> bool': 'Returns true if the collection contains the given integer.',
    'ExceptWith: int seq -> unit': 'Removes all items in the supplied sequence from this set.',
    'IntersectWith: int seq -> unit': 'Keeps only items that also occur in the supplied sequence.',
    'SetEquals: int seq -> bool': 'Checks whether both collections contain the same distinct items.',
    'UnionWith: byte array seq -> unit': 'Adds all buffers in the supplied sequence to this set.',
    'System.Span`1': 'A view over a contiguous region of memory, such as part of an array.',
    "AsSpan: int * int -> Span<'T>": (
        'Creates a span over part of the array, from a start index for a given length.'),
    "AsSpan: System.Collections.Generic.List<'T> -> System.Span<'T>": (
        "Returns a span over the list's current storage. "
        'Adding or removing items while the span is in use leaves it stale.'),
    'Slice: int * int -> Span<int>': (
        'Returns the part of this span that starts at an index and has a given length.'),
    'Add: int -> unit': 'Adds an item to the end of the list.',
    'Add: Car -> unit': 'Adds an item to the end of the list.',
    'IsReadOnly: bool': 'True when items can\'t be added or removed.',
    "ForAll: 'T seq * System.Predicate<'T> -> bool": 'True when the function returns true for every item.',
    'TryAdd: int * Item -> bool': (
        'Adds the key and value if the key is absent and returns true. '
        'Returns false and changes nothing if the key is present.'),
    'Push: byte array -> unit': 'Puts an item on top of the stack.',
    'Pop: unit -> byte array': (
        'Removes and returns the item at the top of the stack. Throws if the stack is empty.'),
    'Exchange: byref<float> * float -> float': (
        'Sets a variable to a new value and returns the original value, as an atomic operation.'),
    'Microsoft.FSharp.Collections.ListModule': 'Functions for working with F# lists.',
    'Microsoft.FSharp.Collections.MapModule': 'Functions for working with immutable maps of keys to values.',
    'Microsoft.FSharp.Collections.SetModule': 'Functions for working with immutable sets of distinct values.',
    "nameof: 'T -> string": 'Returns the name of a symbol as a string without evaluating it.',
    'option': 'Some holds a value. None means there is no value.',
    'Some': 'Wraps a value in an option.',
    'None': 'An option with no value.',
    'Ok': 'A successful result carrying the returned value.',
    'Error': 'A failed result carrying the reason for failure.',
    '(&&): bool -> bool -> bool': 'Both sides must be true. If the left side is false, F# skips the right side.',
    '(||): bool -> bool -> bool': 'At least one side must be true. If the left side is true, F# skips the right side.',
    "forall2: ('T1 -> 'T2 -> bool) -> 'T1 list -> 'T2 list -> bool": (
        'Checks pairs at matching positions. Stops at the first false result. '
        'Throws if one list ends before the other while checking pairs.'),
}


def format_tooltip(match):
    # Isolated snippets get a synthetic module name derived from the staged page.
    code = re.sub(r'^Dotnetprove_[\w-]+\.md_fsharp-\d+\.', '', match[1])
    result = f'<code>{code}</code>'
    if not match[2]:
        return result
    signature = html.unescape(code)
    description = html.unescape(match[2])
    if signature in TOOLTIP_TEXT:
        description = TOOLTIP_TEXT[signature]
    elif signature == '``.ctor``: bool -> unit' and description.startswith('Initializes the .'):
        description = 'Initializes the instance with the supplied Boolean value.'
    elif signature == 'Assume: bool -> unit' and 'code analysis' in description:
        description = 'Tells analysis tools to assume this condition holds.'
    elif signature.startswith('Value: ') and 'valid underlying value' in description:
        description = 'Returns the stored value. Throws InvalidOperationException if HasValue is false.'
    elif signature == 'IsEmpty: bool' and 'current span' in description:
        description = 'True if the span contains no elements.'
    elif signature == 'Length: int' and 'dimensions' in description:
        description = 'The total number of elements across all dimensions of the array.'
    elif signature.startswith("fold: ('State -> "):
        description = ('Starts with the supplied state, updates it once per element '
                       'from left to right and returns the final state.')
    elif signature.startswith(('(', '``', 'Microsoft.FSharp.')) or signature[0].islower():
        # FSharp.Core puts the summary before parameter lists and examples.
        # Keep the full remarks for DotNetProve attributes and proof markers.
        description = description.splitlines()[0]
        if len(description) > 180:
            description = description.partition('. ')[0]
        if not description.endswith(('.', '?', '!')):
            description += '.'
    elif signature.startswith(('Item:', 'ContainsKey:', 'Ticks:')):
        description = description.splitlines()[0]
    return result + f'<p>{html.escape(description)}</p>'


def finish(sidebar, routes, forward):
    write_redirects(forward)
    for name in ['content', 'fonts', 'images']:
        shutil.copytree(DOCS / name, OUTPUT / name, dirs_exist_ok=True)
    # The link checker reads the forwarded headings from here.
    (OUTPUT / 'content/moved.json').write_text(json.dumps(
        {page: {old: '../' + new for old, new in targets.items() if old} for page, targets in forward.items()},
        indent=1), encoding='utf-8')
    shutil.copyfile(ROOT / 'vscode/icon.png', OUTPUT / 'images/icon.png')
    shutil.copyfile(DOCS / 'index.html', OUTPUT / 'index.html')
    for path in OUTPUT.rglob('*.html'):
        text = path.read_text(encoding='utf-8')
        if 'id="sidebar-root"' not in text:
            continue
        text = re.sub(r'(?<=role="tooltip" popover>)<code>([^<]+)</code>(?:<p>([^<]+)</p>)?',
                      format_tooltip, text)
        up = '../' * (len(path.relative_to(OUTPUT).parts) - 1)
        # Replace only FsLiveDocs' document list. Keep the API tree, filter,
        # current-page highlighting and disclosure controls.
        text, count = re.subn(r'(<h3 id="docs"[^>]*>.*?</h3><ul[^>]*>).*?(</ul></div><div data-sidebar-section=)',
                              lambda match: match[1] + sidebar.replace('@root@', up) + match[2], text, flags=re.S)
        if count != 1:
            raise SystemExit(f'Cannot find the documentation sidebar in {path}')
        url = path.relative_to(OUTPUT).as_posix()
        if url in routes:
            section, label, heading = routes[url]
            home = f'{section}/index.html'
            text = text.replace(f'href="{up}{home}" class="hover:text-primary',
                                f'href="{up}{home}" aria-current="location" class="hover:text-primary', 1)
            if url != home:
                trail = f'<a href="{up}{home}">{html.escape(label)}</a>'
                if heading and heading != 'Topic guides':
                    anchor = re.sub('[^a-z0-9]+', '-', heading.lower()).strip('-')
                    if section == 'leetcode':
                        home = 'leetcode/study-plan.html'
                    trail += f' / <a href="{up}{home}#{anchor}">{html.escape(heading)}</a>'
                crumb = f'<nav aria-label="Breadcrumb" data-pagefind-ignore class="doc-trail">{trail}</nav>'
                text = text.replace('<h1 ', crumb + '<h1 ', 1)
        text = text.replace('</head>', f'<link rel="icon" href="{up}images/icon.png"></head>')
        text = text.replace('</body>', f'<script src="{up}content/highlight.min.js" defer></script>'
                                       f'<script src="{up}content/csharp.js" defer></script>'
                                       f'<script src="{up}content/navigation.js" defer></script>'
                                       f'<script src="{up}content/tables.js" defer></script></body>')
        moved = {old: '../' + new for old, new in forward.get(url, {}).items()}
        if moved:
            text = text.replace('<head>', '<head><script>(m => { const go = () => {'
                                'const to = m[decodeURIComponent(location.hash.slice(1))];'
                                'if (to) { const url = new URL(to, location.href);'
                                ' url.search = location.search; location.replace(url); } };'
                                "go(); addEventListener('hashchange', go); })("
                                f'{json.dumps(moved)})</script>', 1)
        text = text.replace(' md:prose-lg', '')
        text = text.replace('<main ', '<main data-pagefind-body ', 1)
        path.write_text(text, encoding='utf-8')
    for page in routes:
        if not (OUTPUT / page).is_file():
            raise SystemExit(f'Missing page: {page}')


def main():
    sidebar, routes, forward = prepare()
    projects = [str(ROOT / name) for name in CONFIG['projects']]
    for project in projects:
        run('dotnet', 'build', project, '-v:q', '-nologo')
    if OUTPUT.exists():
        shutil.rmtree(OUTPUT)
    run('dotnet', 'livedocs', 'build', *projects, '--version', 'latest',
        '--interactive', 'false', '--banner', 'false')
    finish(sidebar, routes, forward)
    run('npx', '--yes', 'pagefind@1.5.2', '--site', 'output')
    run(sys.executable, 'scripts/check-doc-links.py')


if __name__ == '__main__':
    main()
