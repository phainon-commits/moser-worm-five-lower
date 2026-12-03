import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree35448
import Dec03.CloudFourTree35449
import Dec03.CloudFourTree35421
import Dec03.CloudFourTree35573
import Dec03.CloudFourTree35581
import Dec03.CloudFourTree35582
import Dec03.CloudFourTree35583
import Dec03.CloudFourTree35584
import Dec03.CloudFourTree35553
import Dec03.CloudFourTree35536
import Dec03.CloudFourTree35538
import Dec03.CloudFourTree35489
import Dec03.CloudFourTree35543
import Dec03.CloudFourTree35537
import Dec03.CloudFourTree35539
import Dec03.CloudFourTree35490
import Dec03.CloudFourTree35541
import Dec03.CloudFourTree35544
import Dec03.CloudFourTree35423
import Dec03.CloudFourTree35436
import Dec03.CloudFourTree35579
import Dec03.CloudFourTree35562
import Dec03.CloudFourTree35426
import Dec03.CloudFourTree35427
import Dec03.CloudFourTree35429
import Dec03.CloudFourTree35554
import Dec03.CloudFourTree36569
import Dec03.CloudFourTree14134
import Dec03.CloudFourTree14136
import Dec03.CloudFourTree15167
import Dec03.CloudFourTree14132
import Dec03.CloudFourTree14138
import Dec03.CloudFourTree14140
import Dec03.CloudFourTree14144
import Dec03.CloudFourTree14146
import Dec03.CloudFourTree15174
import Dec03.CloudFourTree15175
import Dec03.CloudFourTree14127
import Dec03.CloudFourTree14128
import Dec03.CloudFourTree14137
import Dec03.CloudFourTree14129
import Dec03.CloudFourTree14130
import Dec03.CloudFourTree14131
import Dec03.CloudFourTree14133
import Dec03.CloudFourTree14139
import Dec03.CloudFourTree14141
import Dec03.CloudFourTree14147
import Dec03.CloudFourTree14148
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0080
def cuts : List Cut := CloudFourTree35448.cuts ++ CloudFourTree35449.cuts ++ CloudFourTree35421.cuts ++ CloudFourTree35573.cuts ++ CloudFourTree35581.cuts ++ CloudFourTree35582.cuts ++ CloudFourTree35583.cuts ++ CloudFourTree35584.cuts ++ CloudFourTree35553.cuts ++ CloudFourTree35536.cuts ++ CloudFourTree35538.cuts ++ CloudFourTree35489.cuts ++ CloudFourTree35543.cuts ++ CloudFourTree35537.cuts ++ CloudFourTree35539.cuts ++ CloudFourTree35490.cuts ++ CloudFourTree35541.cuts ++ CloudFourTree35544.cuts ++ CloudFourTree35423.cuts ++ CloudFourTree35436.cuts ++ CloudFourTree35579.cuts ++ CloudFourTree35562.cuts ++ CloudFourTree35426.cuts ++ CloudFourTree35427.cuts ++ CloudFourTree35429.cuts ++ CloudFourTree35554.cuts ++ CloudFourTree36569.cuts ++ CloudFourTree14134.cuts ++ CloudFourTree14136.cuts ++ CloudFourTree15167.cuts ++ CloudFourTree14132.cuts ++ CloudFourTree14138.cuts ++ CloudFourTree14140.cuts ++ CloudFourTree14144.cuts ++ CloudFourTree14146.cuts ++ CloudFourTree15174.cuts ++ CloudFourTree15175.cuts ++ CloudFourTree14127.cuts ++ CloudFourTree14128.cuts ++ CloudFourTree14137.cuts ++ CloudFourTree14129.cuts ++ CloudFourTree14130.cuts ++ CloudFourTree14131.cuts ++ CloudFourTree14133.cuts ++ CloudFourTree14139.cuts ++ CloudFourTree14141.cuts ++ CloudFourTree14147.cuts ++ CloudFourTree14148.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append CloudFourTree35448.covers (CloudFourRegistrySupport.append CloudFourTree35449.covers (CloudFourRegistrySupport.append CloudFourTree35421.covers (CloudFourRegistrySupport.append CloudFourTree35573.covers (CloudFourRegistrySupport.append CloudFourTree35581.covers (CloudFourRegistrySupport.append CloudFourTree35582.covers (CloudFourRegistrySupport.append CloudFourTree35583.covers (CloudFourRegistrySupport.append CloudFourTree35584.covers (CloudFourRegistrySupport.append CloudFourTree35553.covers (CloudFourRegistrySupport.append CloudFourTree35536.covers (CloudFourRegistrySupport.append CloudFourTree35538.covers (CloudFourRegistrySupport.append CloudFourTree35489.covers (CloudFourRegistrySupport.append CloudFourTree35543.covers (CloudFourRegistrySupport.append CloudFourTree35537.covers (CloudFourRegistrySupport.append CloudFourTree35539.covers (CloudFourRegistrySupport.append CloudFourTree35490.covers (CloudFourRegistrySupport.append CloudFourTree35541.covers (CloudFourRegistrySupport.append CloudFourTree35544.covers (CloudFourRegistrySupport.append CloudFourTree35423.covers (CloudFourRegistrySupport.append CloudFourTree35436.covers (CloudFourRegistrySupport.append CloudFourTree35579.covers (CloudFourRegistrySupport.append CloudFourTree35562.covers (CloudFourRegistrySupport.append CloudFourTree35426.covers (CloudFourRegistrySupport.append CloudFourTree35427.covers (CloudFourRegistrySupport.append CloudFourTree35429.covers (CloudFourRegistrySupport.append CloudFourTree35554.covers (CloudFourRegistrySupport.append CloudFourTree36569.covers (CloudFourRegistrySupport.append CloudFourTree14134.covers (CloudFourRegistrySupport.append CloudFourTree14136.covers (CloudFourRegistrySupport.append CloudFourTree15167.covers (CloudFourRegistrySupport.append CloudFourTree14132.covers (CloudFourRegistrySupport.append CloudFourTree14138.covers (CloudFourRegistrySupport.append CloudFourTree14140.covers (CloudFourRegistrySupport.append CloudFourTree14144.covers (CloudFourRegistrySupport.append CloudFourTree14146.covers (CloudFourRegistrySupport.append CloudFourTree15174.covers (CloudFourRegistrySupport.append CloudFourTree15175.covers (CloudFourRegistrySupport.append CloudFourTree14127.covers (CloudFourRegistrySupport.append CloudFourTree14128.covers (CloudFourRegistrySupport.append CloudFourTree14137.covers (CloudFourRegistrySupport.append CloudFourTree14129.covers (CloudFourRegistrySupport.append CloudFourTree14130.covers (CloudFourRegistrySupport.append CloudFourTree14131.covers (CloudFourRegistrySupport.append CloudFourTree14133.covers (CloudFourRegistrySupport.append CloudFourTree14139.covers (CloudFourRegistrySupport.append CloudFourTree14141.covers (CloudFourRegistrySupport.append CloudFourTree14147.covers (CloudFourTree14148.covers)))))))))))))))))))))))))))))))))))))))))))))))
#print axioms covers
end FifthStrict.CloudFourRegistry0080
