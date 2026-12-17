#!/usr/bin/env python3
"""Stage the repository guides for FsLiveDocs, then index and check the site."""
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

# Sidebar order. Keep existing guides at their original paths for GitHub, the
# extension and agent skills. New pages live in the corresponding section.
SECTIONS = {
    'get-started': ['get-started/index', '../vscode/README'],
    'tutorial': ['tutorial/index', 'tutorial/find-the-overflow', 'tutorial/fix-the-counter'],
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
    'agents': ['agents/index', 'agents/codex', 'agents/claude-code', 'agents/prompts'],
    'reference': ['reference/index', 'cli', 'mcp', 'support'],
}


def run(*args):
    subprocess.run(args, cwd=ROOT, check=True)


def prepare():
    # Numeric prefixes control sidebar order and disappear from published URLs.
    pages = {}
    for number, (section, names) in enumerate(SECTIONS.items(), 1):
        for order, name in enumerate(names):
            source = (DOCS / (name + '.md')).resolve()
            slug = 'vscode' if name == '../vscode/README' else source.stem
            pages[source] = (section, slug, number, order)
    missing = {p.resolve() for p in DOCS.rglob('*.md')} - pages.keys()
    if missing:
        names = ', '.join(sorted(str(p.relative_to(DOCS)) for p in missing))
        raise SystemExit(f'Add these guides to SECTIONS before publishing: {names}')
    if CONTENT.exists():
        shutil.rmtree(CONTENT)
    expected = []
    for source, (section, slug, number, order) in pages.items():
        body = source.read_text(encoding='utf-8')
        title = body.splitlines()[0].removeprefix('# ')
        if slug == 'index':
            title = next(item['label'] for item in CONFIG['navigation']
                         if item['href'] == f'{section}/index.html')

        def link(match):
            url = urlsplit(match[1])
            if url.scheme or url.netloc or not url.path:
                return match[0]
            target = (source.parent / url.path).resolve()
            if target in pages:
                group, page, *_ = pages[target]
                href = f'../{group}/{page}.html'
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
    return expected


def finish(expected):
    for name in ['content', 'fonts', 'images']:
        shutil.copytree(DOCS / name, OUTPUT / name, dirs_exist_ok=True)
    shutil.copyfile(ROOT / 'vscode/icon.png', OUTPUT / 'images/icon.png')
    shutil.copyfile(DOCS / 'index.html', OUTPUT / 'index.html')
    for path in OUTPUT.rglob('*.html'):
        text = path.read_text(encoding='utf-8')
        if 'id="sidebar-root"' not in text:
            continue
        up = '../' * (len(path.relative_to(OUTPUT).parts) - 1)
        for item in CONFIG['navigation']:
            group = item['href'].split('/')[0]
            text = re.sub(rf'(data-docs-group="{group}"><summary[^>]*><span>)[^<]*(</span>)',
                          rf"\g<1>{item['label']}\g<2>", text)
        text = text.replace('</head>', f'<link rel="icon" href="{up}images/icon.png"></head>')
        text = text.replace('</body>', f'<script src="{up}content/highlight.min.js" defer></script>'
                                       f'<script src="{up}content/csharp.js" defer></script>'
                                       f'<script src="{up}content/tables.js" defer></script></body>')
        text = text.replace(' md:prose-lg', '')
        text = text.replace('<main ', '<main data-pagefind-body ', 1)
        path.write_text(text, encoding='utf-8')
    for page in expected:
        if not (OUTPUT / page).is_file():
            raise SystemExit(f'Missing page: {page}')


def main():
    pages = prepare()
    projects = [str(ROOT / name) for name in CONFIG['projects']]
    for project in projects:
        run('dotnet', 'build', project, '-v:q', '-nologo')
    if OUTPUT.exists():
        shutil.rmtree(OUTPUT)
    run('dotnet', 'livedocs', 'build', *projects, '--version', 'latest',
        '--interactive', 'false', '--banner', 'false')
    finish(pages)
    run('npx', '--yes', 'pagefind@1.5.2', '--site', 'output')
    run(sys.executable, 'scripts/check-doc-links.py')


if __name__ == '__main__':
    main()
