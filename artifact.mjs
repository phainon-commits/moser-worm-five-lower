import {DefaultArtifactClient} from '@actions/artifact'
import {readdir, stat} from 'node:fs/promises'
import {join, resolve} from 'node:path'

const [mode, owner, arg, destination] = process.argv.slice(2)
if (!/^(base|base-1|base-2|lane-[0-9]{2})$/.test(owner)) throw Error('Invalid owner')
const client = new DefaultArtifactClient()
const tagFor = (attempt, file) => {
  if (!/^(receipt\.json|objects-[0-9]{4}\.zip)$/.test(file)) throw Error('Invalid volume')
  return 'proof-' + attempt + '-' + owner + '-' + file
}
const tag = file => tagFor(process.env.GITHUB_RUN_ATTEMPT, file)
if (mode === 'upload') {
  const folder = resolve(arg)
  const files = (await readdir(folder)).sort()
  if (!files.includes('receipt.json') || files.length > 500) throw Error('Invalid artifact count')
  for (const file of files) {
    const path = join(folder, file)
    if ((await stat(path)).size >= 499934464) throw Error('Oversized volume ' + file)
    const result = await client.uploadArtifact(tag(file), [path], folder, {compressionLevel: 0, retentionDays: 3})
    if (!result.id || result.size >= 500000000) throw Error('Upload size or ID check failed ' + file)
    console.log(tag(file), result.id, result.size)
  }
} else if (mode === 'download') {
  const maxAttempt = Math.max(1, Number(process.env.GITHUB_RUN_ATTEMPT || 1))
  let artifact = null
  let lastErr = null
  for (let a = maxAttempt; a >= 1; a--) {
    try {
      const res = await client.getArtifact(tagFor(a, arg))
      artifact = res.artifact
      break
    } catch (e) {
      lastErr = e
    }
  }
  if (!artifact) throw lastErr
  if (artifact.size >= 500000000) throw Error('Oversized artifact')
  await client.downloadArtifact(artifact.id, {path: resolve(destination)})
} else {
  throw Error('Expected upload or download')
}
