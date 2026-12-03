import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree23299
import Dec03.CloudFourTree23328
import Dec03.CloudFourTree23329
import Dec03.CloudFourTree23330
import Dec03.CloudFourTree23331
import Dec03.CloudFourTree23333
import Dec03.CloudFourTree23334
import Dec03.CloudFourTree23335
import Dec03.CloudFourTree23336
import Dec03.CloudFourTree23337
import Dec03.CloudFourTree23338
import Dec03.CloudFourTree23339
import Dec03.CloudFourTree23340
import Dec03.CloudFourTree23342
import Dec03.CloudFourTree23363
import Dec03.CloudFourTree23364
import Dec03.CloudFourTree23365
import Dec03.CloudFourTree23368
import Dec03.CloudFourTree23369
import Dec03.CloudFourTree23370
import Dec03.CloudFourTree23371
import Dec03.CloudFourTree23373
import Dec03.CloudFourTree23376
import Dec03.CloudFourTree23379
import Dec03.CloudFourTree23380
import Dec03.CloudFourTree23382
import Dec03.CloudFourTree23383
import Dec03.CloudFourTree23384
import Dec03.CloudFourTree23385
import Dec03.CloudFourTree23386
import Dec03.CloudFourTree23387
import Dec03.CloudFourTree23388
import Dec03.CloudFourTree23391
import Dec03.CloudFourTree23392
import Dec03.CloudFourTree23393
import Dec03.CloudFourTree23394
import Dec03.CloudFourTree23396
import Dec03.CloudFourTree23397
import Dec03.CloudFourTree23398
import Dec03.CloudFourTree23400
import Dec03.CloudFourTree23404
import Dec03.CloudFourTree23405
import Dec03.CloudFourTree23406
import Dec03.CloudFourTree23414
import Dec03.CloudFourTree23416
import Dec03.CloudFourTree23418
import Dec03.CloudFourTree23419
import Dec03.CloudFourTree23420
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0073
def cuts : List Cut := CloudFourTree23299.cuts ++ CloudFourTree23328.cuts ++ CloudFourTree23329.cuts ++ CloudFourTree23330.cuts ++ CloudFourTree23331.cuts ++ CloudFourTree23333.cuts ++ CloudFourTree23334.cuts ++ CloudFourTree23335.cuts ++ CloudFourTree23336.cuts ++ CloudFourTree23337.cuts ++ CloudFourTree23338.cuts ++ CloudFourTree23339.cuts ++ CloudFourTree23340.cuts ++ CloudFourTree23342.cuts ++ CloudFourTree23363.cuts ++ CloudFourTree23364.cuts ++ CloudFourTree23365.cuts ++ CloudFourTree23368.cuts ++ CloudFourTree23369.cuts ++ CloudFourTree23370.cuts ++ CloudFourTree23371.cuts ++ CloudFourTree23373.cuts ++ CloudFourTree23376.cuts ++ CloudFourTree23379.cuts ++ CloudFourTree23380.cuts ++ CloudFourTree23382.cuts ++ CloudFourTree23383.cuts ++ CloudFourTree23384.cuts ++ CloudFourTree23385.cuts ++ CloudFourTree23386.cuts ++ CloudFourTree23387.cuts ++ CloudFourTree23388.cuts ++ CloudFourTree23391.cuts ++ CloudFourTree23392.cuts ++ CloudFourTree23393.cuts ++ CloudFourTree23394.cuts ++ CloudFourTree23396.cuts ++ CloudFourTree23397.cuts ++ CloudFourTree23398.cuts ++ CloudFourTree23400.cuts ++ CloudFourTree23404.cuts ++ CloudFourTree23405.cuts ++ CloudFourTree23406.cuts ++ CloudFourTree23414.cuts ++ CloudFourTree23416.cuts ++ CloudFourTree23418.cuts ++ CloudFourTree23419.cuts ++ CloudFourTree23420.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append CloudFourTree23299.covers (CloudFourRegistrySupport.append CloudFourTree23328.covers (CloudFourRegistrySupport.append CloudFourTree23329.covers (CloudFourRegistrySupport.append CloudFourTree23330.covers (CloudFourRegistrySupport.append CloudFourTree23331.covers (CloudFourRegistrySupport.append CloudFourTree23333.covers (CloudFourRegistrySupport.append CloudFourTree23334.covers (CloudFourRegistrySupport.append CloudFourTree23335.covers (CloudFourRegistrySupport.append CloudFourTree23336.covers (CloudFourRegistrySupport.append CloudFourTree23337.covers (CloudFourRegistrySupport.append CloudFourTree23338.covers (CloudFourRegistrySupport.append CloudFourTree23339.covers (CloudFourRegistrySupport.append CloudFourTree23340.covers (CloudFourRegistrySupport.append CloudFourTree23342.covers (CloudFourRegistrySupport.append CloudFourTree23363.covers (CloudFourRegistrySupport.append CloudFourTree23364.covers (CloudFourRegistrySupport.append CloudFourTree23365.covers (CloudFourRegistrySupport.append CloudFourTree23368.covers (CloudFourRegistrySupport.append CloudFourTree23369.covers (CloudFourRegistrySupport.append CloudFourTree23370.covers (CloudFourRegistrySupport.append CloudFourTree23371.covers (CloudFourRegistrySupport.append CloudFourTree23373.covers (CloudFourRegistrySupport.append CloudFourTree23376.covers (CloudFourRegistrySupport.append CloudFourTree23379.covers (CloudFourRegistrySupport.append CloudFourTree23380.covers (CloudFourRegistrySupport.append CloudFourTree23382.covers (CloudFourRegistrySupport.append CloudFourTree23383.covers (CloudFourRegistrySupport.append CloudFourTree23384.covers (CloudFourRegistrySupport.append CloudFourTree23385.covers (CloudFourRegistrySupport.append CloudFourTree23386.covers (CloudFourRegistrySupport.append CloudFourTree23387.covers (CloudFourRegistrySupport.append CloudFourTree23388.covers (CloudFourRegistrySupport.append CloudFourTree23391.covers (CloudFourRegistrySupport.append CloudFourTree23392.covers (CloudFourRegistrySupport.append CloudFourTree23393.covers (CloudFourRegistrySupport.append CloudFourTree23394.covers (CloudFourRegistrySupport.append CloudFourTree23396.covers (CloudFourRegistrySupport.append CloudFourTree23397.covers (CloudFourRegistrySupport.append CloudFourTree23398.covers (CloudFourRegistrySupport.append CloudFourTree23400.covers (CloudFourRegistrySupport.append CloudFourTree23404.covers (CloudFourRegistrySupport.append CloudFourTree23405.covers (CloudFourRegistrySupport.append CloudFourTree23406.covers (CloudFourRegistrySupport.append CloudFourTree23414.covers (CloudFourRegistrySupport.append CloudFourTree23416.covers (CloudFourRegistrySupport.append CloudFourTree23418.covers (CloudFourRegistrySupport.append CloudFourTree23419.covers (CloudFourTree23420.covers)))))))))))))))))))))))))))))))))))))))))))))))
#print axioms covers
end FifthStrict.CloudFourRegistry0073
