#!/usr/bin/env python3
"""Generate 300-DPI editorial figures for efx-four-agents-pareto-monotone."""

from __future__ import annotations

# Standard Library
import json
from pathlib import Path

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.patches as mpatches  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

HERE = Path(__file__).resolve().parent
NUMBERS_PATH = HERE.parent / 'numbers.json'

NAVY = '#1B4F72'
DARK_NAVY = '#163A54'
GOLD = '#D49B1A'
DARK_GOLD = '#8C5B00'
AMBER_BG = '#FDF6E7'
GREEN = '#1E6B45'
GREEN_BG = '#EAF5EF'
RED = '#A62626'
RED_BG = '#FBEAEA'
TINT = '#EDF3F7'
PANEL = '#F2F4F6'
RULE = '#A6BCCB'
MUTED = '#4A5568'
INK = '#1A1A1A'
TEAL = '#2B7A78'


def configure_style() -> None:
    plt.rcParams.update({
        'font.family': 'sans-serif',
        'font.sans-serif': ['DejaVu Sans'],
        'mathtext.fontset': 'dejavusans',
        'font.size': 7.4,
        'axes.edgecolor': MUTED,
        'axes.linewidth': 0.7,
        'axes.labelcolor': INK,
        'axes.titlesize': 7.5,
        'axes.titleweight': 'bold',
        'axes.titlecolor': DARK_NAVY,
        'axes.labelsize': 6.9,
        'xtick.labelsize': 6.2,
        'ytick.labelsize': 6.2,
        'legend.frameon': True,
        'legend.framealpha': 0.94,
        'legend.edgecolor': RULE,
    })


def tidy(ax) -> None:
    ax.spines['top'].set_visible(False)
    ax.spines['right'].set_visible(False)
    ax.grid(True, color='#E2E8F0', linewidth=0.5, zorder=0)


def make_hero(outpath: Path, vals: dict[str, dict[str, str]]) -> None:
    fig, (ax_a, ax_b, ax_c) = plt.subplots(
        1, 3, figsize=(6.70, 1.92), dpi=300,
        gridspec_kw={'width_ratios': [1.24, 1.05, 1.12], 'wspace': 0.34},
    )
    fig.subplots_adjust(left=0.055, right=0.985, top=0.81, bottom=0.22)

    # Panel (a): B7 valuation matrix + initial split X and unenvied pool {e}
    items = ['a\n(3)', 'b\n(10)', 'c\n(5)', 'd\n(5)', 'e\n(9)', 'f\n(12)', 'g\n(1)']
    agents = ['A0 (10)', 'A1 (12)', 'A2 (6)', 'A3 (8)']
    mat = np.array([
        [0, 10, 0, 5, 9, 0, 0],
        [0, 0, 5, 0, 9, 12, 0],
        [3, 10, 5, 0, 0, 0, 1],
        [3, 0, 0, 5, 0, 12, 0],
    ])
    start_cells = {(0, 1), (1, 5), (2, 2), (2, 6), (3, 0), (3, 3)}

    ax_a.set_xlim(-0.5, 6.5)
    ax_a.set_ylim(3.5, -0.5)
    for r in range(4):
        for c in range(7):
            v = mat[r, c]
            if c == 4:
                fc = RED_BG if v > 0 else '#FAF2F2'
            elif (r, c) in start_cells:
                fc = GREEN_BG
            elif v > 0:
                fc = TINT
            else:
                fc = '#FFFFFF'
            ec = GREEN if (r, c) in start_cells else (RED if c == 4 else '#CBD5E1')
            lw = 1.25 if (r, c) in start_cells else (0.95 if c == 4 else 0.5)
            ax_a.add_patch(mpatches.Rectangle(
                (c - 0.46, r - 0.44), 0.92, 0.88,
                facecolor=fc, edgecolor=ec, linewidth=lw, zorder=2,
            ))
            txt_col = RED if (c == 4 and v > 0) else (DARK_NAVY if v > 0 else '#94A3B8')
            weight = 'bold' if ((r, c) in start_cells or (c == 4 and v > 0)) else 'normal'
            ax_a.text(c, r, str(v), ha='center', va='center', fontsize=6.2,
                      color=txt_col, fontweight=weight, zorder=3)
    ax_a.set_xticks(range(7))
    ax_a.set_xticklabels(items, fontsize=5.6)
    ax_a.set_yticks(range(4))
    ax_a.set_yticklabels(agents, fontsize=5.8)
    ax_a.tick_params(length=0)
    ax_a.set_title('(a) Instance $B_7$: start (green), pool $e$ (red)', fontsize=6.7, pad=5)
    for sp in ax_a.spines.values():
        sp.set_visible(False)

    # Panel (b): Sharp dichotomy in item count m for n = 4 restricted additive agents
    ms = np.arange(1, 13)
    ax_b.axvspan(0.6, 6.45, color=GREEN_BG, alpha=0.85, zorder=1)
    ax_b.axvspan(6.55, 12.4, color=RED_BG, alpha=0.85, zorder=1)
    ax_b.axvline(6.5, color=DARK_NAVY, lw=1.0, ls='--', zorder=2)

    y_pos = np.where(ms <= 6, 1.0, 0.0)
    ax_b.scatter(ms[ms <= 6], y_pos[ms <= 6], s=26, c=GREEN, marker='o', edgecolor='white', lw=0.5, zorder=4)
    ax_b.scatter(ms[ms >= 7], y_pos[ms >= 7], s=28, c=RED, marker='X', edgecolor='white', lw=0.4, zorder=4)
    ax_b.text(3.30, 0.56, 'Thm 6 ($m \\leq n+2$)\nAll $v \\geq 0$: holds', ha='center', va='center',
              fontsize=4.95, color=GREEN, fontweight='bold', zorder=5)
    ax_b.text(9.75, 0.56, 'Thms 1, 4 ($m \\geq 7$)\n$B_7$ + padding: fails', ha='center', va='center',
              fontsize=4.95, color=RED, fontweight='bold', zorder=5)
    ax_b.annotate('$B_7$', xy=(7, 0.05), xytext=(8.1, 0.25), fontsize=5.6, color=RED, fontweight='bold',
                  arrowprops=dict(arrowstyle='->', color=RED, lw=0.7), zorder=6)
    ax_b.set_xlim(0.3, 12.7)
    ax_b.set_ylim(-0.22, 1.25)
    ax_b.set_xticks([2, 4, 6, 7, 9, 12])
    ax_b.set_yticks([0.0, 1.0])
    ax_b.set_yticklabels(['Fails', 'Holds'], fontsize=6.0)
    ax_b.set_xlabel('number of items $m$ ($n = 4$)', fontsize=6.7, labelpad=2)
    ax_b.set_title('(b) Sharp threshold at $m = n + 3 = 7$', fontsize=6.8, pad=5)
    tidy(ax_b)

    # Panel (c): Exhaustive census of 4^7 = 16,384 partitions (B7 vs B7_pos)
    cats = ['EFX$^+$', 'EFX$_0$', 'EFX$^+$ +\nfloors', 'EFX$_0$ +\nfloors']
    b7_counts = [
        int(vals['b7_efxplus_count']['raw']),
        int(vals['b7_efx0_count']['raw']),
        int(vals['b7_efxplus_floors_count']['raw']),
        int(vals['b7_efx0_floors_count']['raw']),
    ]
    pos_counts = [
        int(vals['pos_efxplus_count']['raw']),
        int(vals['pos_efx0_count']['raw']),
        int(vals['pos_efxplus_floors_count']['raw']),
        int(vals['pos_efx0_floors_count']['raw']),
    ]
    xs = np.arange(len(cats))
    w = 0.34
    # Plot raw counts on symlog scale so 0 renders cleanly at baseline 0 with no stub bar
    b1 = ax_c.bar(xs - w / 2, b7_counts, width=w, bottom=0.0,
                  color=NAVY, edgecolor=DARK_NAVY, lw=0.5, label='$B_7$ (restricted)', zorder=3)
    b2 = ax_c.bar(xs + w / 2, pos_counts, width=w, bottom=0.0,
                  color=GOLD, edgecolor=DARK_GOLD, lw=0.5, label='$B_7^+$ (strictly pos.)', zorder=3)
    ax_c.set_yscale('symlog', linthresh=1.0, linscale=0.55)
    ax_c.set_ylim(0, 6500)
    for rect, raw_c in zip(b1, b7_counts):
        ytxt = 0.28 if raw_c == 0 else rect.get_height() * 1.22
        ax_c.text(rect.get_x() + rect.get_width() / 2, ytxt,
                  f'{raw_c:,}', ha='center', va='bottom', fontsize=5.3,
                  color=DARK_NAVY, fontweight='bold')
    for rect, raw_c in zip(b2, pos_counts):
        ytxt = 0.28 if raw_c == 0 else rect.get_height() * 1.22
        ax_c.text(rect.get_x() + rect.get_width() / 2, ytxt,
                  f'{raw_c:,}', ha='center', va='bottom', fontsize=5.3,
                  color=DARK_GOLD, fontweight='bold')
    ax_c.set_xticks(xs)
    ax_c.set_xticklabels(cats, fontsize=5.2)
    ax_c.set_yticks([0, 1, 10, 100, 1000])
    ax_c.set_yticklabels(['0', '1', '10', '100', '1000'], fontsize=5.8)
    ax_c.set_ylabel('allocations (symlog, of $16{,}384$)', fontsize=6.1, labelpad=1.5)
    ax_c.set_title('(c) Census of all $4^7$ partitions', fontsize=6.8, pad=5)
    ax_c.legend(loc='upper right', fontsize=5.3, handlelength=0.9, borderpad=0.2, labelspacing=0.18)
    tidy(ax_c)

    fig.savefig(outpath, dpi=300)
    plt.close(fig)


def make_architecture(outpath: Path, vals: dict[str, dict[str, str]]) -> None:
    fig = plt.figure(figsize=(6.90, 2.88), dpi=300)
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, 6.90)
    ax.set_ylim(0, 2.88)
    ax.axis('off')

    def card(x, y, w, h, title, lines, fc, ec, tc):
        ax.add_patch(mpatches.FancyBboxPatch(
            (x, y), w, h, boxstyle='round,pad=0,rounding_size=0.06',
            facecolor=fc, edgecolor=ec, linewidth=0.9, zorder=2))
        ax.text(x + 0.08, y + h - 0.075, title, fontsize=7.1, fontweight='bold',
                color=tc, va='top', ha='left', zorder=3)
        cy = y + h - 0.24
        for ln in lines:
            ax.text(x + 0.08, cy, ln, fontsize=6.05, color=INK, va='top', ha='left', zorder=3)
            cy -= 0.160

    card(0.08, 1.44, 2.08, 1.24, '1. Positive Bound ($m \\leq n+2$)', [
        'Prop 5: envied-pool reduction',
        '  envy-cycle rotation + path shift',
        '  reaches complete or unenvied pool',
        'Thm 6 ($n \\geq 2, m \\leq n+2, v \\geq 0$):',
        '  empty/size-1 source or unique $s_0$',
        '  champion-in-reach finishes by rank',
    ], GREEN_BG, GREEN, GREEN)

    card(0.08, 0.08, 2.08, 1.24, '2. Sharp Counterexample $B_7$', [
        'Thm 1 ($n=4, m=7$, restricted):',
        '  start $(\\{b\\},\\{f\\},\\{c,g\\},\\{a,d\\})$, pool $\\{e\\}$',
        '  floors $(10,12,6,8)$ force $f\\in Y_1$',
        '  EFX$_0$ forces $Y_1=\\{f\\}$, then $Y_3, Y_0, Y_2$',
        '  $e$ breaks EFX$_0$ in every bundle',
        '  $\\Rightarrow$ no Pareto-monotone EFX$_0$',
    ], RED_BG, RED, RED)

    card(2.34, 1.44, 2.24, 1.24, '3. Separation & $m \\geq 7$ Padding', [
        'Thm 2 ($B_7$ witnesses):',
        '  complete EFX$_0$: $(\\{a,e,g\\},\\{f\\},\\{b\\},\\{c,d\\})$',
        '  Pareto EFX$^+$: $(\\{b,e\\},\\{f\\},\\{c,g\\},\\{a,d\\})$',
        'Thm 3 ($B_7^+$: $100p_g$ vs $1$):',
        '  strictly positive: no Pareto-monotone ext.',
        'Thm 4: $k$ dummies $\\Rightarrow$ fails $\\forall m \\geq 7$',
    ], AMBER_BG, GOLD, DARK_GOLD)

    card(2.34, 0.08, 2.24, 1.24, '4. Structural EFX$_0$ Reductions', [
        'Lem 7: distinct favourites lift EFX$_0$',
        '  from $m-n$ items to all $m$ items',
        'Prop 8 (Hall): min-item counterexample',
        '  must fail Hall on favourite sets',
        'Lem 9: unenvied single-wanter extension',
        'Prop 10: $v_i(g)+\\varepsilon 2^g$ breaks all ties',
    ], TINT, NAVY, DARK_NAVY)

    card(4.76, 1.44, 2.06, 1.24, '5. Pure-Kernel Lean 4', [
        'Package: EFXFourAgents',
        '5/5 main + 5/5 supporting = 10/10',
        '10 compared in Challenge/Solution',
        '113 audited decls in Verify.lean',
        '42 calibrations + 6 sat. witnesses',
        '0 sorry | 0 native_decide | std axioms',
    ], GREEN_BG, TEAL, DARK_NAVY)

    tot_s = vals['total_partitions']['tex']
    efx0_s = vals['b7_efx0_count']['raw']
    efxp_s = vals['b7_efxplus_count']['tex']
    pos_efx0_s = vals['pos_efx0_count']['raw']
    pad_m = vals['pad_max_m']['raw']
    sub_s = vals['b7_subsets_per_agent']['raw']
    card(4.76, 0.08, 2.06, 1.24, '6. Exact Python Replay', [
        'Hermetic compute.py (zero floats):',
        f'  all ${tot_s}$ partitions of $B_7, B_7^+$',
        f'  $B_7$: {efx0_s} EFX$_0$, ${efxp_s}$ EFX$^+$, 0 Pareto EFX$_0$',
        f'  $B_7^+$: {pos_efx0_s} EFX$_0=$ EFX$^+$, 0 Pareto EFX$_0$',
        f'  padded starts verified $m=8\\ldots {pad_m}$',
        f'  $\\varepsilon=1/129$: {sub_s} distinct sums/agent',
    ], PANEL, MUTED, DARK_NAVY)

    # Logical dependency arrows (cleanly routed inside inter-card gutters & top rail):
    # Card 1 (m<=n+2) -> Card 5 (Lean) along crisp top rail (zero box crossings);
    # Card 2 (B7) -> Card 3 (Thms 2, 3, 4 build on B7); Cards 3/4 -> Card 5 (Lean) & Card 6 (Python)
    ax.plot([1.12, 1.12, 5.79], [2.68, 2.81, 2.81], color=GREEN, lw=0.9, solid_joinstyle='round', zorder=1)
    ax.annotate('', xy=(5.79, 2.68), xytext=(5.79, 2.81), arrowprops=dict(arrowstyle='-|>', color=GREEN, lw=0.9, shrinkA=0, shrinkB=0))
    ax.annotate('', xy=(2.32, 1.56), xytext=(2.18, 1.20), arrowprops=dict(arrowstyle='-|>', color=RED, lw=0.9))
    ax.annotate('', xy=(4.74, 2.06), xytext=(4.60, 2.06), arrowprops=dict(arrowstyle='-|>', color=MUTED, lw=0.85))
    ax.annotate('', xy=(4.74, 1.62), xytext=(4.60, 1.18), arrowprops=dict(arrowstyle='-|>', color=MUTED, lw=0.85))
    ax.annotate('', xy=(4.74, 0.70), xytext=(4.60, 0.70), arrowprops=dict(arrowstyle='-|>', color=MUTED, lw=0.85))
    ax.annotate('', xy=(4.74, 1.16), xytext=(4.60, 1.60), arrowprops=dict(arrowstyle='-|>', color=MUTED, lw=0.85))

    fig.savefig(outpath, dpi=300)
    plt.close(fig)


def main() -> int:
    assert NUMBERS_PATH.exists(), f'missing {NUMBERS_PATH}'
    data = json.loads(NUMBERS_PATH.read_text(encoding='utf-8'))
    assert data['values']['total_partitions']['raw'] == '16384'
    configure_style()
    make_hero(HERE / 'hero_graphic.png', data['values'])
    make_architecture(HERE / 'architecture.png', data['values'])
    print('GENERATED 2 EFX-FOUR-AGENTS FIGURES OK')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
