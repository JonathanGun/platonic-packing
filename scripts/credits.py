"""Credit lines (found_by) that name everyone a packing passed through (28 Nov 2026, Alejandro's rule: a refinement
names the person who did the refinement AND the person who originally discovered the packing).

A credit is a lead name followed by bracketed notes, e.g.
  konoha-ily2 (Hirotaka Nakano) (community contribution, URL; refinement of the packing by Alejandro Zarzuelo)
`split` separates the lead (which may itself contain a bracket, as in "konoha-ily2 (Hirotaka Nakano)") from the notes.
`chain` writes a credit compactly for use inside another credit, keeping every name: what it refined, where its
search started, whose packings fill its cells, the larger packing it was cut from, the certificate refinement."""
import re

NOTE_START = ('community contribution', 'their packing for n + 1', 'search started from', 'published packing', 're-tightened',
              'arrows', 'nested construction', 'contribution', 'refinement of the packing', 'cells filled', 'certificate refinement',
              'refining the packing', 'starting from', 'with cells', 'cut from')
SFX = ' (their packing for n + 1 minus one piece)'
SEARCH = "Alejandro Zarzuelo's search"


def _top_split(s, sep=';'):
    out, depth, cur = [], 0, ''
    for ch in s:
        if ch == '(': depth += 1
        elif ch == ')': depth -= 1
        if ch == sep and depth == 0: out.append(cur); cur = ''
        else: cur += ch
    out.append(cur)
    return [x.strip() for x in out if x.strip()]


def split(credit):
    """(lead, [note, ...]) with the notes in order"""
    s, notes = (credit or '').strip(), []
    while s.endswith(')'):
        depth = 0
        for i in range(len(s) - 1, -1, -1):
            if s[i] == ')': depth += 1
            elif s[i] == '(':
                depth -= 1
                if depth == 0: break
        inner = s[i + 1:-1].strip()
        if not inner.lower().startswith(NOTE_START): break
        notes[:0] = _top_split(inner); s = s[:i].rstrip()
    return s, notes


def chain(credit):
    """the credit written compactly, without links, keeping every name it mentions"""
    lead, notes = split(credit)
    items = []
    for x in notes:
        lx = x.lower()
        if lx.startswith(('community contribution', 'contribution')):
            rest = [y.strip() for y in x.split(',')[1:] if y.strip() and not y.strip().startswith(('http', 'issue'))]
            items += rest
        elif lx.startswith('refinement of the packing by'): items.append('refining the packing by ' + x[len('refinement of the packing by'):].strip())
        elif lx.startswith('search started from the packing of'): items.append('starting from the packing of ' + x[len('search started from the packing of'):].strip())
        elif lx.startswith('cells filled with packings by'): items.append('with cells filled with packings by ' + x[len('cells filled with packings by'):].strip())
        elif lx.startswith('their packing for n + 1'): items.append('cut from their packing for n + 1')
        elif lx.startswith('published packing'): items.append('published packing')
        elif lx.startswith('re-tightened'): items.append('re-tightened by ' + SEARCH)
        elif lx.startswith('not improved yet') or lx.startswith('imported as'): continue
        else: items.append(x)
    return lead + (f" ({'; '.join(items)})" if items else '')


def lead(credit):
    return split(credit)[0]


def names_in(credit):
    """every person or group a credit mentions (for checks)"""
    out, todo = [], [credit or '']
    while todo:
        c = todo.pop()
        ld, notes = split(c)
        if ld and ld not in out: out.append(ld)
        for x in notes:
            m = re.match(r'(?:refinement of the packing by|refining the packing by|search started from the packing of|starting from the packing of|'
                         r'cells filled with packings by|with cells filled with packings by|certificate refinement by|nested construction using the packing of)\s+(.+)$', x)
            if m:
                for part in _top_split(m.group(1), ','):
                    todo.append(part)
    return out


def derived(credit):
    """the credit of a packing cut from a larger one, whose credit is `credit`"""
    credit = repair(credit or '')
    notes = split(credit)[1]
    return credit if notes and notes[-1].startswith('their packing for n + 1') else f'{credit}{SFX}'


_KNOWN = None


def known_names():
    """full names of contributors and sources, to complete a credit that arrived cut short"""
    global _KNOWN
    if _KNOWN is None:
        import json, os
        root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
        names = {'Alejandro Zarzuelo', 'PingYou Ltd', 'konoha-ily2 (Hirotaka Nakano)', 'PolyPack (Michael Sinko using Opus 5.5)',
                 'Timo Berthold, Dominik Kamp, Gioni Mexi, Sebastian Pokutta and Imre Pólik'}
        for fn in ('external_records.json', 'community_records.json'):
            try:
                for e in json.load(open(os.path.join(root, 'docs', fn), encoding='utf-8')).get('entries', []):
                    for k in ('author',):
                        if e.get(k) and e[k].count('(') == e[k].count(')'): names.add(lead(e[k]))
            except Exception: pass
        _KNOWN = sorted(names, key=len, reverse=True)
    return _KNOWN


def repair(credit):
    """a credit cut short (unbalanced brackets, e.g. '... (published packing, imported as a starting poi'): the open
    note is completed from its kind, and a name cut short is completed from the known names"""
    s = (credit or '').strip()
    if s.count('(') == s.count(')'): return s
    depth, opens = 0, []
    for i, ch in enumerate(s):
        if ch == '(': opens.append(i)
        elif ch == ')' and opens: opens.pop()
    if not opens: return s
    i = opens[0]; head, tail = s[:i].rstrip(), s[i + 1:]
    head = repair(head)
    parts = [p.strip() for p in _top_split(tail.replace('(', ' ').replace(')', ' '))]
    keep = []
    for p in parts:
        lp = p.lower()
        m = re.match(r'(refinement of the packing by|search started from the packing of|cells filled with packings by)\s+(.*)$', p)
        if m:
            part = m.group(2).strip()
            full = next((k for k in known_names() if k.startswith(part) or part.startswith(k)), None)
            if full: keep.append(f'{m.group(1)} {full}')
            continue
        if lp.startswith('published packing'): keep.append('published packing')
        elif lp.startswith('community contribution'):
            url = re.search(r'https://github\.com/\S+/issues/\d+', p)
            keep.append('community contribution' + (f', {url.group(0)}' if url else ''))
        elif lp.startswith('their packing for n + 1'): keep.append('their packing for n + 1 minus one piece')
    return head + (f" ({'; '.join(keep)})" if keep else '')
