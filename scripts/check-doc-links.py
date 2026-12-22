#!/usr/bin/env python3
"""Check local links, assets, fragments and code tooltips in the generated docs."""
import json
import re
import sys
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1] / 'output'


class Page(HTMLParser):
    def __init__(self, path):
        super().__init__()
        self.ids = set()
        self.links = []
        self.in_tooltip = False
        self.broken_tips = set()
        self.redirect = False
        self.feed(path.read_text(encoding='utf-8'))

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if 'id' in attrs:
            self.ids.add(attrs['id'])
        if tag == 'a' and 'name' in attrs:
            self.ids.add(attrs['name'])
        if attrs.get('data-fsdocs-tip'):
            self.links.append('#' + attrs['data-fsdocs-tip'])
        if attrs.get('role') == 'tooltip':
            self.in_tooltip = True
        for name in ('href', 'src'):
            if attrs.get(name):
                self.links.append(attrs[name])
        if tag == 'meta' and attrs.get('http-equiv', '').lower() == 'refresh':
            self.redirect = True
            target = re.search(r'url=(.*)', attrs.get('content', ''), re.I)
            if target:
                self.links.append(target[1].strip())

    def handle_endtag(self, tag):
        if tag == 'div':
            self.in_tooltip = False

    def handle_data(self, data):
        # Catch dropped XML references and generated snippet names in hover text.
        if self.in_tooltip and re.search(r'\.md_fsharp-\d+\.|where holds\b| [.,;](?:\s|$)', data):
            self.broken_tips.add(data[:100])


def main():
    pages = {path.resolve(): Page(path) for path in ROOT.rglob('*.html')}
    if not pages:
        raise SystemExit('No generated documentation; run scripts/build-docs.py first.')
    errors = set()
    # Forwarded headings are only in a script, so check them as links from the old page.
    moved = json.loads((ROOT / 'content/moved.json').read_text(encoding='utf-8'))
    for name, targets in moved.items():
        old = pages[(ROOT / name).resolve()]
        old.links += targets.values()
        for anchor in targets.keys() & old.ids:
            errors.add(f'{name}: #{anchor} is still on the page but moved.json forwards it')
    for path, page in pages.items():
        for tip in page.broken_tips:
            errors.add(f'{path.relative_to(ROOT)}: incomplete tooltip {tip!r}')
        for link in page.links:
            url = urlsplit(link)
            if url.scheme or url.netloc:
                continue
            target = ((ROOT / unquote(url.path).lstrip('/')) if url.path.startswith('/') else
                      (path.parent / unquote(url.path)) if url.path else path).resolve()
            if target.is_dir():
                target /= 'index.html'
            if not target.is_file():
                errors.add(f'{path.relative_to(ROOT)}: missing {link}')
            elif url.fragment and target in pages and not pages[target].redirect:
                if unquote(url.fragment) not in pages[target].ids:
                    errors.add(f'{path.relative_to(ROOT)}: missing fragment {link}')
    if errors:
        print('\n'.join(sorted(errors)))
        return 1
    print(f'Checked local links and fragments in {len(pages)} HTML pages.')
    return 0


if __name__ == '__main__':
    sys.exit(main())
