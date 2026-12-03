const {spawnSync} = require('node:child_process')
const {resolve} = require('node:path')
const root = process.env.GITHUB_WORKSPACE
const stage = process.env.INPUT_STAGE
const shard = process.env.INPUT_SHARD || ''
const work = resolve(root, '../cloud-work')
if (!['base','leaves','final'].includes(stage)) throw Error('Invalid stage')
if (!process.env.ACTIONS_RUNTIME_TOKEN) throw Error('Artifact runtime credentials missing')
const match = /^(\d+)\/(\d+)$/.exec(shard)
if (stage === 'leaves' && !match) throw Error('Invalid shard')
const owner = stage === 'base' ? 'base' : stage === 'final' ? 'join' : 'lane-' + match[1].padStart(2,'0')
function run(executable, args) {
  const r = spawnSync(executable,args,{cwd:root,stdio:'inherit'})
  if (r.error) throw r.error
  if (r.status !== 0) throw Error(executable + ' failed with ' + (r.status ?? r.signal))
}
run('bash',['-c','test "$(nproc)" -ge 4 && awk \'/^MemTotal:/ { exit !($2 >= 14336000) }\' /proc/meminfo'])
const options = ['--work',resolve(work,owner),'--jobs',process.env.LEAN_JOBS,
  '--max-download-bytes',process.env.MAX_OBJECT_BYTES]
if (stage !== 'base') options.push('--remote')
if (stage === 'leaves') options.push('--shard',shard)
run('bash',['bootstrap.sh',work,stage,...options])
if (stage !== 'final') run(process.execPath,['artifact.mjs','upload',owner,resolve(work,owner,'out')])
