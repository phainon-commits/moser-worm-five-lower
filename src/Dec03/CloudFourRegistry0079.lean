import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree15164
import Dec03.CloudFourTree22739
import Dec03.CloudFourTree22801
import Dec03.CloudFourTree22803
import Dec03.CloudFourTree14113
import Dec03.CloudFourTree35345
import Dec03.CloudFourTree14111
import Dec03.CloudFourTree35338
import Dec03.CloudFourTree35340
import Dec03.CloudFourTree35341
import Dec03.CloudFourTree36570
import Dec03.CloudFourTree21920
import Dec03.CloudFourTree21921
import Dec03.CloudFourTree21927
import Dec03.CloudFourTree21928
import Dec03.CloudFourTree21930
import Dec03.CloudFourTree35433
import Dec03.CloudFourTree21989
import Dec03.CloudFourTree21991
import Dec03.CloudFourTree21990
import Dec03.CloudFourTree21992
import Dec03.CloudFourTree35425
import Dec03.CloudFourTree14118
import Dec03.CloudFourTree14119
import Dec03.CloudFourTree35458
import Dec03.CloudFourTree21918
import Dec03.CloudFourTree21919
import Dec03.CloudFourTree35574
import Dec03.CloudFourTree21879
import Dec03.CloudFourTree35375
import Dec03.CloudFourTree21892
import Dec03.CloudFourTree21893
import Dec03.CloudFourTree21924
import Dec03.CloudFourTree21993
import Dec03.CloudFourTree35400
import Dec03.CloudFourTree35402
import Dec03.CloudFourTree35385
import Dec03.CloudFourTree21899
import Dec03.CloudFourTree35413
import Dec03.CloudFourTree35372
import Dec03.CloudFourTree35401
import Dec03.CloudFourTree35412
import Dec03.CloudFourTree21916
import Dec03.CloudFourTree21925
import Dec03.CloudFourTree21926
import Dec03.CloudFourTree14169
import Dec03.CloudFourTree36563
import Dec03.CloudFourTree36568
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0079
def cuts : List Cut := CloudFourTree15164.cuts ++ CloudFourTree22739.cuts ++ CloudFourTree22801.cuts ++ CloudFourTree22803.cuts ++ CloudFourTree14113.cuts ++ CloudFourTree35345.cuts ++ CloudFourTree14111.cuts ++ CloudFourTree35338.cuts ++ CloudFourTree35340.cuts ++ CloudFourTree35341.cuts ++ CloudFourTree36570.cuts ++ CloudFourTree21920.cuts ++ CloudFourTree21921.cuts ++ CloudFourTree21927.cuts ++ CloudFourTree21928.cuts ++ CloudFourTree21930.cuts ++ CloudFourTree35433.cuts ++ CloudFourTree21989.cuts ++ CloudFourTree21991.cuts ++ CloudFourTree21990.cuts ++ CloudFourTree21992.cuts ++ CloudFourTree35425.cuts ++ CloudFourTree14118.cuts ++ CloudFourTree14119.cuts ++ CloudFourTree35458.cuts ++ CloudFourTree21918.cuts ++ CloudFourTree21919.cuts ++ CloudFourTree35574.cuts ++ CloudFourTree21879.cuts ++ CloudFourTree35375.cuts ++ CloudFourTree21892.cuts ++ CloudFourTree21893.cuts ++ CloudFourTree21924.cuts ++ CloudFourTree21993.cuts ++ CloudFourTree35400.cuts ++ CloudFourTree35402.cuts ++ CloudFourTree35385.cuts ++ CloudFourTree21899.cuts ++ CloudFourTree35413.cuts ++ CloudFourTree35372.cuts ++ CloudFourTree35401.cuts ++ CloudFourTree35412.cuts ++ CloudFourTree21916.cuts ++ CloudFourTree21925.cuts ++ CloudFourTree21926.cuts ++ CloudFourTree14169.cuts ++ CloudFourTree36563.cuts ++ CloudFourTree36568.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append CloudFourTree15164.covers (CloudFourRegistrySupport.append CloudFourTree22739.covers (CloudFourRegistrySupport.append CloudFourTree22801.covers (CloudFourRegistrySupport.append CloudFourTree22803.covers (CloudFourRegistrySupport.append CloudFourTree14113.covers (CloudFourRegistrySupport.append CloudFourTree35345.covers (CloudFourRegistrySupport.append CloudFourTree14111.covers (CloudFourRegistrySupport.append CloudFourTree35338.covers (CloudFourRegistrySupport.append CloudFourTree35340.covers (CloudFourRegistrySupport.append CloudFourTree35341.covers (CloudFourRegistrySupport.append CloudFourTree36570.covers (CloudFourRegistrySupport.append CloudFourTree21920.covers (CloudFourRegistrySupport.append CloudFourTree21921.covers (CloudFourRegistrySupport.append CloudFourTree21927.covers (CloudFourRegistrySupport.append CloudFourTree21928.covers (CloudFourRegistrySupport.append CloudFourTree21930.covers (CloudFourRegistrySupport.append CloudFourTree35433.covers (CloudFourRegistrySupport.append CloudFourTree21989.covers (CloudFourRegistrySupport.append CloudFourTree21991.covers (CloudFourRegistrySupport.append CloudFourTree21990.covers (CloudFourRegistrySupport.append CloudFourTree21992.covers (CloudFourRegistrySupport.append CloudFourTree35425.covers (CloudFourRegistrySupport.append CloudFourTree14118.covers (CloudFourRegistrySupport.append CloudFourTree14119.covers (CloudFourRegistrySupport.append CloudFourTree35458.covers (CloudFourRegistrySupport.append CloudFourTree21918.covers (CloudFourRegistrySupport.append CloudFourTree21919.covers (CloudFourRegistrySupport.append CloudFourTree35574.covers (CloudFourRegistrySupport.append CloudFourTree21879.covers (CloudFourRegistrySupport.append CloudFourTree35375.covers (CloudFourRegistrySupport.append CloudFourTree21892.covers (CloudFourRegistrySupport.append CloudFourTree21893.covers (CloudFourRegistrySupport.append CloudFourTree21924.covers (CloudFourRegistrySupport.append CloudFourTree21993.covers (CloudFourRegistrySupport.append CloudFourTree35400.covers (CloudFourRegistrySupport.append CloudFourTree35402.covers (CloudFourRegistrySupport.append CloudFourTree35385.covers (CloudFourRegistrySupport.append CloudFourTree21899.covers (CloudFourRegistrySupport.append CloudFourTree35413.covers (CloudFourRegistrySupport.append CloudFourTree35372.covers (CloudFourRegistrySupport.append CloudFourTree35401.covers (CloudFourRegistrySupport.append CloudFourTree35412.covers (CloudFourRegistrySupport.append CloudFourTree21916.covers (CloudFourRegistrySupport.append CloudFourTree21925.covers (CloudFourRegistrySupport.append CloudFourTree21926.covers (CloudFourRegistrySupport.append CloudFourTree14169.covers (CloudFourRegistrySupport.append CloudFourTree36563.covers (CloudFourTree36568.covers)))))))))))))))))))))))))))))))))))))))))))))))
#print axioms covers
end FifthStrict.CloudFourRegistry0079
