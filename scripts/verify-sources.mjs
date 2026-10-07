import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import { fileURLToPath } from 'node:url';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const hashes = JSON.parse(fs.readFileSync(path.join(root, 'provenance/source-hashes.json'), 'utf8'));
for (const file of hashes.files) {
  if (path.isAbsolute(file.path) || file.path.split(/[\\/]/).includes('..'))
    throw new Error('Unsafe source path in hash manifest.');
  const data = fs.readFileSync(path.join(root, file.path));
  const actual = crypto.createHash('sha256').update(data).digest('hex');
  if (actual !== file.sha256 || data.length !== file.bytes)
    throw new Error(`Audited source mismatch: ${file.path}`);
}
const lock = JSON.parse(fs.readFileSync(path.join(root, 'provenance/geometry-import-lock.json'), 'utf8'));
for (const file of lock) {
  if (path.isAbsolute(file.path) || file.path.split(/[\\/]/).includes('..'))
    throw new Error('Unsafe upstream source path in lock.');
  const data = fs.readFileSync(path.join(root, 'formalization', file.path));
  const sha256 = crypto.createHash('sha256').update(data).digest('hex');
  const blob = crypto.createHash('sha1').update(`blob ${data.length}\0`).update(data).digest('hex');
  if (sha256 !== file.sha256 || blob !== file.git_blob_sha1 || data.length !== file.bytes)
    throw new Error(`Upstream source mismatch: ${file.path}`);
}
console.log(`Verified ${hashes.files.length} audited source files; ${lock.length} unchanged upstream Git blobs. This is source identity checking, not a proof run.`);
