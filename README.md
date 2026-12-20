# Klem Country

![Klem Country specimen](documentation/specimen.png)

A condensed western display font with pointed spurs and flared serifs. The lowercase keys are small capitals, centred on the capitals.

- **Klem Country**: solid letters.
- **Klem Country Rough**: the same letters with a worn print texture.

Version 1.300. 332 glyphs, covering Google's Latin Core set, including the macron vowels used in te reo Māori.

## Origin

Redrawn from the lettering on the egg cartons of Nicki's Eggs in New Zealand, with Nicki's OK. We don't know who drew the
original lettering. The rest of the alphabet, figures and accents were drawn to match it.

## Install

Download the files in `fonts/ttf/` and open them. Web fonts are in `fonts/webfonts/`.

To put an outline on the text, use Klem Country. An outline on Rough also goes round every speckle.

## Build

```
pip install fonttools brotli shapely numpy ufoLib2 ufo2ft
python3 sources/build.py
```

This draws `sources/KlemCountry-Regular.ufo` and builds both fonts.

## Licence

SIL Open Font License 1.1. See [OFL.txt](OFL.txt).
