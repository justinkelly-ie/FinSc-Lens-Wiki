# FinSc-Lens-Wiki

**Literate Idris 2 specifications and `QTT 0` proofs for [`FinSc-Lens`](../FinSc-Lens).**

## Pages

- [`LensSterlingSpec.md`](Library/Wiki/LensSterlingSpec.md) — Overview of `FinSc-Lens` and full Sterling Definition Audit (Recognition + Equality across every `data`, `record`, and type alias).
- [`LensHorizonSpec.md`](Library/Wiki/LensHorizonSpec.md) — Literate walkthrough and `QTT 0 Refl` proofs covering `Observer = Time` horizons, Goh spread stream freeze-out, quenched `TopologicalRelic` skeletons, and exact `Proportion` / `Rotor` external readouts.

## Building & Running

```bash
cd FinSc-Lens-Wiki
idris2 --build FinSc-Lens-Wiki.ipkg
./build/exec/finsc-lens-wiki
```

## License

Released under the MIT License.
