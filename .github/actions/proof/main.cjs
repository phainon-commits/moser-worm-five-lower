const {spawnSync} = require('node:child_process')
const {resolve} = require('node:path')
const root = process.env.GITHUB_WORKSPACE
const stage = process.env.INPUT_STAGE
const shard = process.env.INPUT_SHARD || ''
const work = resolve(root, '../cloud-work')
if (!['base','base-1','base-2','base-3','leaves','final'].includes(stage)) throw Error('Invalid stage')
if (!process.env.ACTIONS_RUNTIME_TOKEN) throw Error('Artifact runtime credentials missing')
const match = /^(\d+)\/(\d+)$/.exec(shard)
if (stage === 'leaves' && !match) throw Error('Invalid shard')
const owner = stage === 'base' ? 'base' : stage === 'base-1' ? 'base-1' : stage === 'base-2' ? 'base-2' : stage === 'base-3' ? 'base-3' : stage === 'final' ? 'join' : 'lane-' + match[1].padStart(2,'0')
const uploadOwner = stage === 'base-3' ? 'base' : owner
function run(executable, args) {
  const r = spawnSync(executable,args,{cwd:root,stdio:'inherit'})
  if (r.error) throw r.error
  if (r.status !== 0) throw Error(executable + ' failed with ' + (r.status ?? r.signal))
}
run('bash',['-c','test "$(nproc)" -ge 4 && awk \'/^MemTotal:/ { exit !($2 >= 14336000) }\' /proc/meminfo'])
const jobs = stage === 'base-3' ? '1' : process.env.LEAN_JOBS
const options = ['--work',resolve(work,owner),'--jobs',jobs,
  '--max-download-bytes',process.env.MAX_OBJECT_BYTES]
if (stage !== 'base' && stage !== 'base-1') options.push('--remote')
if (stage === 'leaves') options.push('--shard',shard)
run('bash',['bootstrap.sh',work,stage,...options])
if (stage !== 'final') run(process.execPath,['artifact.mjs','upload',uploadOwner,resolve(work,owner,'out')])
