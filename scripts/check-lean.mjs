import fs from 'node:fs';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import './verify-sources.mjs';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const formalRoot = path.join(root, 'formalization');
const upstream = fs.readFileSync(path.join(root, 'provenance/geometry-build-order.txt'), 'utf8')
  .split(/\r?\n/).filter(Boolean);
const modules = [...upstream, 'Kiselev.SimplexConstants', 'Kiselev.Density',
  'Kiselev.Balance', 'Kiselev.ExactCertificates', 'Kiselev.Optimization',
  'Kiselev.GeometricBridge', 'Kiselev.GeometricOptimization', 'Kiselev', 'ClaimInspection'];
const modulePattern = /^(OAI\.Geometry\.ProjectionVolume\.[A-Za-z0-9_]+|Kiselev(?:\.[A-Za-z0-9_]+)?|ClaimInspection)$/;
if (modules.some(module => !modulePattern.test(module))) throw new Error('Unexpected module in build order.');
if (process.argv.includes('--list')) {
  console.log(modules.join('\n'));
  process.exit(0);
}
if (process.argv.length > 2) throw new Error('Only --list is supported.');
const env = { ...process.env, LEAN_NUM_THREADS: '2', MATHLIB_NO_CACHE_ON_UPDATE: '1' };
const version = spawnSync('lake', ['env', 'lean', '--version'], { cwd: formalRoot, env, encoding: 'utf8' });
if (version.error || version.status !== 0 || !/Lean \(version 4\.34\.1(?:,|\))/.test(version.stdout))
  throw new Error('Expected a working Lean 4.34.1 toolchain and pinned dependencies.');
const localCheck = path.join(root, 'local-check');
fs.mkdirSync(localCheck, { recursive: true });
const logPath = path.join(localCheck, 'lean-check.txt');
fs.writeFileSync(logPath, version.stdout, 'utf8');
const allowed = new Set(['propext', 'Classical.choice', 'Quot.sound']);
for (const module of modules) {
  const relative = module.replaceAll('.', '/');
  const source = `${relative}.lean`;
  const olean = `.lake/build/lib/lean/${relative}.olean`;
  const ilean = `.lake/build/lib/lean/${relative}.ilean`;
  fs.mkdirSync(path.dirname(path.join(formalRoot, olean)), { recursive: true });
  const args = ['env', 'lean', '-DautoImplicit=false', '-o', olean, '-i', ilean, source];
  console.log(`COMMAND lake ${args.join(' ')}`);
  const result = spawnSync('lake', args, { cwd: formalRoot, env, encoding: 'utf8', maxBuffer: 16 * 1024 * 1024 });
  const output = (result.stdout ?? '') + (result.stderr ?? '');
  process.stdout.write(output);
  const receipt = `COMMAND lake ${args.join(' ')}\n${output}\nEXIT ${module} ${result.status}\n`;
  fs.appendFileSync(logPath, receipt, 'utf8');
  if (result.error || result.status !== 0 || /sorryAx|Lean\.ofReduceBool|declaration uses ['"]sorry['"]/.test(output))
    throw new Error(`Rejected Lean check: ${module}`);
  if (module === 'Kiselev') {
    const reports = [...output.matchAll(/'([^']+)' depends on axioms: \[([^\]]*)\]/g)];
    if (reports.length !== 29) throw new Error('Expected exactly 29 final root axiom reports.');
    for (const [, declaration, names] of reports) {
      const axioms = names.split(',').map(name => name.trim()).filter(Boolean);
      if (axioms.some(name => !allowed.has(name))) throw new Error(`Unexpected axiom: ${declaration}`);
    }
  }
}
console.log(`All ${modules.length} selected modules checked serially. Inspect the fresh theorem statements in local-check/lean-check.txt.`);
