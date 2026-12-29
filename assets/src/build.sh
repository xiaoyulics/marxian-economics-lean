#!/bin/bash
# Rebuild the README graphics: assets/{banner,theorems,map}-{light,dark}.svg (needs TeX Live and poppler).
set -euo pipefail
cd "$(dirname "$0")"
python3 goodwin_orbits.py > goodwin_orbits.tex
for doc in banner theorems map; do
  for mode in light dark; do
    pre=""; [ "$mode" = dark ] && pre='\def\darkmode{}'
    pdflatex -interaction=nonstopmode -halt-on-error -jobname="$doc-$mode" "${pre}\input{$doc}" >/dev/null
    pdftocairo -svg "$doc-$mode.pdf" "../$doc-$mode.svg"
  done
done
rm -f *.aux *.log *.pdf
echo "wrote $(ls ../*.svg | wc -l | tr -d ' ') SVG files"
