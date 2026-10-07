# Historical console encoding

The accepted integration log and later six-statement inspection were valid UTF-8 files containing text produced by misdecoding Lean UTF-8 output as CP437. The separate readable companion reverses only that encoding step; it changes no proof statement or source. Raw machine-specific logs and private receipts are not included in this public package.

For the exact original logged bytes, the strict reversible recipe is:

```python
stored = raw_bytes.decode("utf-8", errors="strict")
recovered = stored.encode("cp437", errors="strict").decode("utf-8", errors="strict")
assert recovered.encode("utf-8").decode("cp437") == stored
```

Original integration-log SHA-256: `dbbc2eff8897b1fad79d0149be579e2adb802e1b955c3e7af60b586d8f5f1779`. Supplemental inspection-log SHA-256: `f1437224cfdcad3ca5b030524b423ab9e395fbcb77a3f2eb9bdfe9acbe3754e6`. Both round trips were checked losslessly. Apply this recovery only to these exact original logs, never to already-correct UTF-8. A new run of the included Node compiler wrapper captures UTF-8 directly.
