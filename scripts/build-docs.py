#!/usr/bin/env python3
"""Stage the repository guides for FsLiveDocs, then index and check the site."""
import html
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path
from urllib.parse import urlsplit

ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / 'docs'
CONTENT = ROOT / '.livedocs/content'
OUTPUT = ROOT / 'output'
CONFIG = json.loads((ROOT / '.livedocs/config.json').read_text(encoding='utf-8'))

# Sections that moved out of long pages. Links to the old headings still arrive
# at the original page, which forwards them. Keep entries for published URLs.
MOVED = json.loads((DOCS / 'content/moved.json').read_text(encoding='utf-8'))

# Published URLs stay independent of the navigation groups.
SECTIONS = {
    'get-started': ['get-started/index', '../vscode/README'],
    'concepts': ['concepts/index', 'concepts/proof-results', 'proofs', 'self-verification'],
    'how-to': [
        'how-to/index', 'how-to/cli-cookbook', 'how-to/troubleshooting',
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
        'topics/recursion', 'topics/loops', 'topics/arrays', 'topics/totals', 'topics/list-pipelines',
        'topics/state-machines', 'topics/workflow-invariants', 'topics/workflow-identities',
        'topics/decision-tables', 'topics/exceptions', 'topics/integer-overflow', 'topics/side-effects',
        'topics/type-contracts', 'topics/compare-implementations', 'topics/discover-contracts',
        'topics/assumptions', 'topics/spec-strength', 'topics/ownership-transfers', 'topics/arena-lifetimes',
        'topics/linked-lists', 'topics/binary-trees', 'topics/prefix-sets-and-grids',
        'topics/replay', 'topics/trusted-contracts', 'topics/shims', 'topics/review-branch',
    ],
    'leetcode': [
        'leetcode/index', 'leetcode/study-plan', 'leetcode/merge-strings-alternately',
        'leetcode/greatest-common-divisor-of-strings', 'leetcode/kids-with-the-greatest-number-of-candies',
        'leetcode/can-place-flowers', 'leetcode/reverse-vowels-of-a-string',
        'leetcode/reverse-words-in-a-string', 'leetcode/product-of-array-except-self',
        'leetcode/increasing-triplet-subsequence', 'leetcode/string-compression',
        'leetcode/move-zeroes', 'leetcode/is-subsequence', 'leetcode/container-with-most-water',
        'leetcode/max-number-of-k-sum-pairs',
        'leetcode/maximum-average-subarray-i',
        'leetcode/maximum-number-of-vowels-in-a-substring-of-given-length',
        'leetcode/max-consecutive-ones-iii',
        'leetcode/longest-subarray-of-1s-after-deleting-one-element',
        'leetcode/find-the-highest-altitude',
        'leetcode/find-pivot-index',
        'leetcode/find-the-difference-of-two-arrays',
        'leetcode/unique-number-of-occurrences',
        'leetcode/determine-if-two-strings-are-close',
        'leetcode/equal-row-and-column-pairs',
        'leetcode/reverse-linked-list', 'leetcode/delete-node-in-a-bst',
        'leetcode/house-robber', 'leetcode/implement-trie', 'leetcode/prover-gaps',
    ],
    'agents': ['agents/index', 'agents/codex', 'agents/claude-code', 'agents/prompts'],
    'reference': [
        'reference/index', 'cli', 'reference/reports', 'mcp', 'support',
        'reference/objects', 'reference/arrays-and-spans', 'reference/collections',
        'reference/linked-structures', 'reference/fsharp', 'reference/fsharp-lists',
        'reference/text-and-numbers', 'reference/types-and-nullability',
    ],
}


# The chapters remain independently runnable by check-doc-snippets.py.
# These destinations also handle published bookmarks and external deep links.
CHAPTERS = {
    'tutorial/index': 'set-up-a-scratch-project',
    'tutorial/find-the-overflow': 'find-the-overflow',
    'tutorial/fix-the-counter': 'fix-the-counter',
    'tutorial/write-a-spec': 'check-it-with-a-spec',
}
REDIRECTS = {name: 'get-started/index#' + anchor for name, anchor in CHAPTERS.items()}
REDIRECTS['topics/index'] = 'how-to/index'


def first_proof(intro):
    # Only the repository reader needs the links between separate files.
    intro, _ = intro.split('## Try a first proof')
    parts = [intro, '<a id="try-a-first-proof"></a>\n<a id="tutorial"></a>']
    for name in CHAPTERS:
        body = (DOCS / (name + '.md')).read_text(encoding='utf-8')
        if name == 'tutorial/index':
            body = body[body.index('## Set up a scratch project'):]
        else:
            body = re.sub(r'^(#+) ', r'#\1 ', body, flags=re.M)
        body = re.sub(r'\n\[[^\n]+ →\]\([^)]+\)\s*$', '', body)
        # The chapter's relative links start in tutorial/, one directory
        # beside get-started/. Resolve local links from there as well.
        parts.append(re.sub(r'\]\(([^/()]+\.md(?:#[^)]*)?)\)', r'](../tutorial/\1)', body))
    return '\n\n'.join(part.strip() for part in parts) + '\n'


def write_redirects():
    for old, target in REDIRECTS.items():
        path = OUTPUT / (old + '.html')
        path.parent.mkdir(parents=True, exist_ok=True)
        page, _, fragment = target.partition('#')
        href = '../' + page + '.html' + (('#' + fragment) if fragment else '')
        # Keep ?lang=fsharp and any more specific section in an old bookmark.
        path.write_text(f'''<!doctype html><html lang="en"><head><meta charset="utf-8">
<title>DotNetProve</title>
<script>
const to = new URL("{href}", location.href);
to.search = location.search;
if (location.hash) to.hash = location.hash;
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
                   'how-to/prove-a-loop': 'Fix a loop that skips the last slot',
                   'topics/loops': 'Loop invariants and termination',
                   'how-to/index': 'Find a guide', 'leetcode/index': 'Explore the proofs',
                   'agents/index': 'Set up an agent', 'reference/index': 'Reference overview'})

    def groups(index, sections, exclude):
        source = DOCS / (index + '.md')
        remaining = {name for section in sections for name in SECTIONS[section]} - exclude
        sources = {(DOCS / (name + '.md')).resolve(): name for name in remaining}
        result = {}
        for part in source.read_text(encoding='utf-8').split('\n## ')[1:]:
            heading, _, content = part.partition('\n')
            for link in re.findall(r'\]\(([^)#]+\.md)(?:#[^)]*)?\)', content):
                name = sources.pop((source.parent / link).resolve(), None)
                if name:
                    result.setdefault(heading, []).append(name)
        if sources:
            raise SystemExit(f'Link these pages from {index}: {list(sources.values())}')
        return result

    sections = {
        'get-started': ['get-started/index', '../vscode/README', 'concepts/proof-results',
                        'concepts/index', 'proofs'],
        'how-to': ['how-to/index', *groups('how-to/index', ['how-to', 'topics'], {'how-to/index'}).items()],
        'leetcode': ['leetcode/index', 'leetcode/study-plan',
                     *groups('leetcode/study-plan', ['leetcode'],
                             {'leetcode/index', 'leetcode/study-plan', 'leetcode/prover-gaps'}).items(),
                     'leetcode/prover-gaps'],
        'agents': SECTIONS['agents'],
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
            source = (DOCS / (name + '.md')).resolve()
            slug = 'vscode' if name == '../vscode/README' else source.stem
            pages[source] = (section, slug, number, order)
    aliases = {DOCS / (name + '.md'): dest for name, dest in REDIRECTS.items()}
    missing = {p.resolve() for p in DOCS.rglob('*.md')} - pages.keys() - aliases.keys()
    if missing:
        names = ', '.join(sorted(str(p.relative_to(DOCS)) for p in missing))
        raise SystemExit(f'Add these guides to SECTIONS before publishing: {names}')
    if CONTENT.exists():
        shutil.rmtree(CONTENT)
    expected = []
    for source, (section, slug, number, order) in pages.items():
        body = source.read_text(encoding='utf-8')
        title = body.splitlines()[0].removeprefix('# ')
        if source == DOCS / 'get-started/index.md':
            body = first_proof(body)

        def link(match):
            url = urlsplit(match[1])
            if url.scheme or url.netloc or not url.path:
                return match[0]
            target = (source.parent / url.path).resolve()
            if target in aliases:
                page, _, anchor = aliases[target].partition('#')
                target = DOCS / (page + '.md')
                url = url._replace(fragment=url.fragment or anchor)
            if target in pages:
                group, page, *_ = pages[target]
                href = '' if target == source and url.fragment else f'../{group}/{page}.html'
            elif target.parent == DOCS / 'images':
                href = '../images/' + target.name
            else:
                if not target.is_file():
                    raise SystemExit(f'{source.name}: missing file {url.path}')
                href = f"{CONFIG['repoUrl']}/blob/main/{target.relative_to(ROOT).as_posix()}"
            return '](' + url._replace(path=href).geturl() + ')'

        body = re.sub(r'\]\(([^)\s]+)\)', link, body)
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
    return sidebar, routes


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
    'System.Span`1': 'A view over a contiguous region of memory, such as part of an array.',
    "AsSpan: int * int -> Span<'T>": (
        'Creates a span over part of the array, from a start index for a given length.'),
    "AsSpan: System.Collections.Generic.List<'T> -> System.Span<'T>": (
        "Returns a span over the list's current storage. "
        'Adding or removing items while the span is in use leaves it stale.'),
    'Slice: int * int -> Span<int>': (
        'Returns the part of this span that starts at an index and has a given length.'),
    'Add: int -> unit': 'Adds an item to the end of the list.',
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


def finish(sidebar, routes):
    write_redirects()
    for name in ['content', 'fonts', 'images']:
        shutil.copytree(DOCS / name, OUTPUT / name, dirs_exist_ok=True)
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
                if heading:
                    directory = home if section == 'how-to' else 'leetcode/study-plan.html'
                    anchor = re.sub('[^a-z0-9]+', '-', heading.lower()).strip('-')
                    trail += f' / <a href="{up}{directory}#{anchor}">{html.escape(heading)}</a>'
                crumb = f'<nav aria-label="Breadcrumb" data-pagefind-ignore class="doc-trail">{trail}</nav>'
                text = text.replace('<h1 ', crumb + '<h1 ', 1)
        text = text.replace('</head>', f'<link rel="icon" href="{up}images/icon.png"></head>')
        text = text.replace('</body>', f'<script src="{up}content/highlight.min.js" defer></script>'
                                       f'<script src="{up}content/csharp.js" defer></script>'
                                       f'<script src="{up}content/navigation.js" defer></script>'
                                       f'<script src="{up}content/tables.js" defer></script></body>')
        moved = MOVED.get(path.relative_to(OUTPUT).as_posix())
        if moved:
            text = text.replace('<head>', '<head><script>(m => { const go = () => {'
                                'const to = m[decodeURIComponent(location.hash.slice(1))];'
                                'if (to) location.replace(to); };'
                                "go(); addEventListener('hashchange', go); })("
                                f'{json.dumps(moved)})</script>', 1)
        text = text.replace(' md:prose-lg', '')
        text = text.replace('<main ', '<main data-pagefind-body ', 1)
        path.write_text(text, encoding='utf-8')
    for page in routes:
        if not (OUTPUT / page).is_file():
            raise SystemExit(f'Missing page: {page}')


def main():
    sidebar, routes = prepare()
    projects = [str(ROOT / name) for name in CONFIG['projects']]
    for project in projects:
        run('dotnet', 'build', project, '-v:q', '-nologo')
    if OUTPUT.exists():
        shutil.rmtree(OUTPUT)
    run('dotnet', 'livedocs', 'build', *projects, '--version', 'latest',
        '--interactive', 'false', '--banner', 'false')
    finish(sidebar, routes)
    run('npx', '--yes', 'pagefind@1.5.2', '--site', 'output')
    run(sys.executable, 'scripts/check-doc-links.py')


if __name__ == '__main__':
    main()
