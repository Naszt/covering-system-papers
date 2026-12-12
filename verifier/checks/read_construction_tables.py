"""Read the displayed assignments in the 40/42/44 appendix and compare their trees."""
import os
import re
import subprocess
import tempfile
from pathlib import Path


PAPERS = Path(__file__).resolve().parents[2]
EXAMPLES = PAPERS / "verifier/examples"
MANUSCRIPT = PAPERS / "papers/minimum-modulus-48/minimum-modulus-48.tex"
MODULI = {"N": 40, "O": 42, "C": 44}


def symbol(raw):
    """Translate a source identifier, independently of the expression it defines."""
    if raw == "X_FULL":
        return ("O", 1), "U", []
    if raw.startswith("C44_"):
        match = re.fullmatch(r"C44_(O34I|R42|A|B|Q|O34|O314|O318|REPAIR42)_?(.*)", raw)
        family, tail = match.groups()
        letter = {"O34I": "i", "R42": "r", "O34": "G", "O314": "G",
                  "O318": "G", "REPAIR42": "R"}.get(family, family)
        indices = {"O34": ["7"], "O314": ["43"], "O318": ["127"]}.get(family)
        return ("C", 44), letter, indices if indices else tail.split("_") if tail else []
    if raw.startswith("O"):
        section, inputs, tail = re.fullmatch(r"O3(\d+)(I?)(?:_(.+))?", raw).groups()
        return ("O", int(section)), "a" if inputs else "F", tail.split("_") if tail else []
    family, section, suffix, tail = re.fullmatch(r"([A-Z])4(\d+)([AB]?)(?:_(.+))?", raw).groups()
    indices = ([suffix] if suffix else []) + (tail.split("_") if tail else [])
    return ("N", int(section)), {"I": "a", "S": "F"}.get(family, family), indices


def identifier_types():
    # Only the names and the list/scalar distinction come from the source. All right
    # sides, slice bounds, branch numbers and operators are read from the Markdown.
    names = {}
    for modulus in MODULI.values():
        source = (EXAMPLES / f"{modulus}.nrec").read_text(encoding="utf-8-sig")
        for kind, raw, bounds in re.findall(r"(?m)^(let|list)\s+(\w+)(?:\[([\d:]+)\])?\s*=", source):
            if bounds:
                low, high = map(int, bounds.split(":"))
                names.update((f"{raw}_{i}", kind) for i in range(low, high + 1))
                names.setdefault(raw, "slice")
            else:
                names[raw] = kind
                base = re.fullmatch(r"(.+)_\d+", raw)
                if base:
                    names.setdefault(base[1], "slice")
    return names


def key_for(raw, here):
    scope, letter, indices = symbol(raw)
    qualifier = "" if here == scope else f"^{{{scope[0]}_{{{scope[1]}}}}}"
    def sub(value):
        if value in ("A", "B"):
            return r"\alpha" if value == "A" else r"\beta"
        if value.isdigit():
            return value
        return r"\mathrm{" + value.replace("piece", "p") + "}"
    return letter + qualifier + ("_{" + ",".join(map(sub, indices)) + "}" if indices else "")


PRINTED_NAME = re.compile(
    r"[A-Za-z](?:\^\{[NOC]_\{\d+\}\})?(?:_\{(?:\\(?:alpha|beta)|\\mathrm\{[^{}]+\}|[\d:,])+\})?"
)


class Formula:
    def __init__(self, scope, names):
        self.names = names
        self.raw = {}
        self.tables = {}
        for name, kind in names.items():
            key = key_for(name, scope)
            if kind != "slice":
                if key in self.raw:
                    raise ValueError(f"Ambiguous symbol {key} in {scope}")
                self.raw[key] = name
            if kind in ("list", "slice"):
                self.tables[key] = name
        self.root = "E_{" + str(MODULI[scope[0]]) + "}"

    def variable(self, token):
        if token == self.root:
            return "cover", ""
        bounds = re.search(r"([_,])\{?(\d+:\d+)\}$", token)
        if bounds:
            base = token[:bounds.start()] + ("}" if bounds[1] == "," else "")
            return self.tables[base] + "[" + bounds[2] + "]", "slice"
        raw = self.raw[token]
        return raw, self.names[raw]

    def parse(self, text):
        self.text, self.pos = text, 0
        return self.sequence()

    def take(self, token):
        if self.text.startswith(token, self.pos):
            self.pos += len(token)
            return True
        return False

    def match(self, pattern):
        match = re.compile(pattern).match(self.text, self.pos)
        if match:
            self.pos = match.end()
        return match

    def sequence(self, end=None):
        values = []
        while self.pos < len(self.text):
            if end and self.take(end):
                return "".join(values)
            values.append(self.atom())
        if end:
            raise ValueError(f"Missing {end} in {self.text}")
        return "".join(values)

    def copy_groups(self, head):
        number, arrow, groups = head.groups()
        mask = ""
        if self.take("_{"):
            offset = self.match(r"\+(\d+)\}")
            if offset:
                mask = "," + offset[1]
            else:
                complement = self.take(r"\neg")
                exits = self.match(r"\\\{([\d,:]+)\\\}\}")
                positions = []
                for part in exits[1].split(","):
                    bounds = list(map(int, part.split(":")))
                    positions.extend(range(bounds[0], bounds[-1] + 1))
                if complement:
                    prime = next(p for p in range(2, int(number) + 1) if int(number) % p == 0)
                    positions = [i for i in range(prime - bool(arrow)) if i not in positions]
                mask = ",[" + ",".join(map(str, positions)) + "]"
        if not self.take("["):
            raise ValueError("Missing input table after copy operator")
        pool = self.sequence("]")
        return f"qcm({number}{'↑' if arrow else ''},{groups},[{pool}]{mask})"

    def atom(self):
        head = self.match(r"\((\d+)(\^\\uparrow)?c_\{(\d+)\}\)")
        if head:
            return self.copy_groups(head)
        if self.take("("):
            inner = self.sequence(")")
            if self.take(r"\star"):
                return f"map({inner},{self.atom()})"
            count = self.match(r"\^\{\[(\d+)\]\}")
            return f"repeat({inner},{count[1]})" if count else f"({inner})"
        if self.take("["):
            return "[" + self.sequence("]") + "]"
        for tex, op in [(r"\operatorname{loc}", "within"), (r"\Sigma", "sum"),
                        ("D_2", "drop01"), ("D_3", "drop2_3"),
                        ("S_2", "shift2"), ("S_3", "shift2_3")]:
            if self.take(tex + "("):
                return op + "(" + self.sequence(")") + ")"
        for head, start in [(r"x^{=}\langle", "x{="), (r"x\langle", "x{")]:
            if self.take(head):
                return start + self.sequence(r"\rangle") + "}"
        for tex, op in [(r"\cdot", "·"), (r"\Box", "?"), (r"^\uparrow", "↑")]:
            if self.take(tex):
                return op
        literal = self.match(r"\d+(?:_\{[\d,]+\})?|[x+,]")
        if literal:
            return literal[0]
        name = self.match(PRINTED_NAME)
        if not name:
            raise ValueError(f"Unknown input at {self.text[self.pos:]}")
        raw, kind = self.variable(name[0])
        return ("$" if kind == "let" else "@") + raw


def read_tables(language):
    names = identifier_types()
    blocks = {m: [] for m in MODULI.values()}
    heading_or_math = re.compile(
        r"^\\label\{tab:" + language + r":(40|42|44)\}$|"
        r"^\\subsubsection\*\{§([34])\.(\d+).*?$|"
        r"^\\subsubsection\*\{(?:Complete tree|整树)\}$|"
        r"\\begin\{aligned\}([\s\S]*?)\\end\{aligned\}", re.M
    )
    manuscript = MANUSCRIPT.read_text(encoding="utf-8")
    prefix = r"\label{tab:" + language + ":"
    start = manuscript.index(prefix + "40}")
    end = manuscript.index(prefix + "finite}", start)
    for match in heading_or_math.finditer(manuscript, start, end):
        if match[1]:
            family = {modulus: key for key, modulus in MODULI.items()}[int(match[1])]
            scope = family, 44 if family == "C" else 0
        elif match[2]:
            scope = family, int(match[3])
        elif not match[4]:
            scope = family, 44 if family == "C" else 0
        else:
            body = re.sub(r"\\\\\s*&\\quad\s*", "", match[4])
            for row in re.split(r"\\\\\s*|,\\qquad\s*", body):
                left, right = "".join(row.split()).split("=", 1)
                name, kind = formula.variable(left.rstrip("&"))
                lhs = ("let " if kind == "slice" else kind + " " if kind else "") + name
                blocks[MODULI[family]].append(f"{lhs}={formula.parse(right)};")
            continue
        formula = Formula(scope, names)
    return {m: "\n".join(rows) for m, rows in blocks.items()}


def main():
    tables = read_tables("EN")
    if tables != read_tables("ZH"):
        raise ValueError("English and Chinese construction tables differ")
    source = (Path(__file__).parent / "compare_recipe.cpp").resolve()
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        executable = work / ("compare.exe" if os.name == "nt" else "compare")
        compile_args = [os.environ.get("CXX", "g++"), "-std=c++23", "-O1",
                        "-I", str(EXAMPLES.parent / "src"), str(source), "-o", str(executable)]
        if os.name == "nt":
            compile_args.append("-static")
        subprocess.run(compile_args, check=True)
        old_parts, new_parts = [], []
        for modulus, current in tables.items():
            original = (EXAMPLES / f"{modulus}.nrec").read_text(encoding="utf-8-sig")
            for target, parts, last in [("original", old_parts, original), ("paper", new_parts, current)]:
                (work / target).write_text("\n".join([*parts, last]), encoding="utf-8")
                parts.append(last[:re.search(r"(?m)^cover\s*=", last).start()])
            print(f"E{modulus}", flush=True)
            subprocess.run([executable, work / "original", work / "paper"], check=True)


if __name__ == "__main__":
    main()
