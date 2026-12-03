import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree21901
import Dec03.CloudFourTree21902
import Dec03.CloudFourTree35461
import Dec03.CloudFourTree35462
import Dec03.CloudFourTree14121
import Dec03.CloudFourTree14122
import Dec03.CloudFourTree14123
import Dec03.CloudFourTree14124
import Dec03.CloudFourTree14157
import Dec03.CloudFourTree14159
import Dec03.CloudFourTree14161
import Dec03.CloudFourTree22856
import Dec03.CloudFourTree22140
import Dec03.CloudFourTree22143
import Dec03.CloudFourTree22167
import Dec03.CloudFourTree22168
import Dec03.CloudFourTree22169
import Dec03.CloudFourTree35843
import Dec03.CloudFourTree36757
import Dec03.CloudFourTree36645
import Dec03.CloudFourTree22797
import Dec03.CloudFourTree14175
import Dec03.CloudFourTree14249
import Dec03.CloudFourTree14250
import Dec03.CloudFourTree14251
import Dec03.CloudFourTree21935
import Dec03.CloudFourTree35735
import Dec03.CloudFourTree35568
import Dec03.CloudFourTree35569
import Dec03.CloudFourTree22009
import Dec03.CloudFourTree22010
import Dec03.CloudFourTree22743
import Dec03.CloudFourTree36572
import Dec03.CloudFourTree36573
import Dec03.CloudFourTree35610
import Dec03.CloudFourTree36646
import Dec03.CloudFourTree22708
import Dec03.CloudFourTree21973
import Dec03.CloudFourTree21975
import Dec03.CloudFourTree14164
import Dec03.CloudFourTree14165
import Dec03.CloudFourTree35524
import Dec03.CloudFourTree21971
import Dec03.CloudFourTree21972
import Dec03.CloudFourTree21974
import Dec03.CloudFourTree21976
import Dec03.CloudFourTree21978
import Dec03.CloudFourTree21977
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0076
def cuts : List Cut := CloudFourTree21901.cuts ++ CloudFourTree21902.cuts ++ CloudFourTree35461.cuts ++ CloudFourTree35462.cuts ++ CloudFourTree14121.cuts ++ CloudFourTree14122.cuts ++ CloudFourTree14123.cuts ++ CloudFourTree14124.cuts ++ CloudFourTree14157.cuts ++ CloudFourTree14159.cuts ++ CloudFourTree14161.cuts ++ CloudFourTree22856.cuts ++ CloudFourTree22140.cuts ++ CloudFourTree22143.cuts ++ CloudFourTree22167.cuts ++ CloudFourTree22168.cuts ++ CloudFourTree22169.cuts ++ CloudFourTree35843.cuts ++ CloudFourTree36757.cuts ++ CloudFourTree36645.cuts ++ CloudFourTree22797.cuts ++ CloudFourTree14175.cuts ++ CloudFourTree14249.cuts ++ CloudFourTree14250.cuts ++ CloudFourTree14251.cuts ++ CloudFourTree21935.cuts ++ CloudFourTree35735.cuts ++ CloudFourTree35568.cuts ++ CloudFourTree35569.cuts ++ CloudFourTree22009.cuts ++ CloudFourTree22010.cuts ++ CloudFourTree22743.cuts ++ CloudFourTree36572.cuts ++ CloudFourTree36573.cuts ++ CloudFourTree35610.cuts ++ CloudFourTree36646.cuts ++ CloudFourTree22708.cuts ++ CloudFourTree21973.cuts ++ CloudFourTree21975.cuts ++ CloudFourTree14164.cuts ++ CloudFourTree14165.cuts ++ CloudFourTree35524.cuts ++ CloudFourTree21971.cuts ++ CloudFourTree21972.cuts ++ CloudFourTree21974.cuts ++ CloudFourTree21976.cuts ++ CloudFourTree21978.cuts ++ CloudFourTree21977.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append CloudFourTree21901.covers (CloudFourRegistrySupport.append CloudFourTree21902.covers (CloudFourRegistrySupport.append CloudFourTree35461.covers (CloudFourRegistrySupport.append CloudFourTree35462.covers (CloudFourRegistrySupport.append CloudFourTree14121.covers (CloudFourRegistrySupport.append CloudFourTree14122.covers (CloudFourRegistrySupport.append CloudFourTree14123.covers (CloudFourRegistrySupport.append CloudFourTree14124.covers (CloudFourRegistrySupport.append CloudFourTree14157.covers (CloudFourRegistrySupport.append CloudFourTree14159.covers (CloudFourRegistrySupport.append CloudFourTree14161.covers (CloudFourRegistrySupport.append CloudFourTree22856.covers (CloudFourRegistrySupport.append CloudFourTree22140.covers (CloudFourRegistrySupport.append CloudFourTree22143.covers (CloudFourRegistrySupport.append CloudFourTree22167.covers (CloudFourRegistrySupport.append CloudFourTree22168.covers (CloudFourRegistrySupport.append CloudFourTree22169.covers (CloudFourRegistrySupport.append CloudFourTree35843.covers (CloudFourRegistrySupport.append CloudFourTree36757.covers (CloudFourRegistrySupport.append CloudFourTree36645.covers (CloudFourRegistrySupport.append CloudFourTree22797.covers (CloudFourRegistrySupport.append CloudFourTree14175.covers (CloudFourRegistrySupport.append CloudFourTree14249.covers (CloudFourRegistrySupport.append CloudFourTree14250.covers (CloudFourRegistrySupport.append CloudFourTree14251.covers (CloudFourRegistrySupport.append CloudFourTree21935.covers (CloudFourRegistrySupport.append CloudFourTree35735.covers (CloudFourRegistrySupport.append CloudFourTree35568.covers (CloudFourRegistrySupport.append CloudFourTree35569.covers (CloudFourRegistrySupport.append CloudFourTree22009.covers (CloudFourRegistrySupport.append CloudFourTree22010.covers (CloudFourRegistrySupport.append CloudFourTree22743.covers (CloudFourRegistrySupport.append CloudFourTree36572.covers (CloudFourRegistrySupport.append CloudFourTree36573.covers (CloudFourRegistrySupport.append CloudFourTree35610.covers (CloudFourRegistrySupport.append CloudFourTree36646.covers (CloudFourRegistrySupport.append CloudFourTree22708.covers (CloudFourRegistrySupport.append CloudFourTree21973.covers (CloudFourRegistrySupport.append CloudFourTree21975.covers (CloudFourRegistrySupport.append CloudFourTree14164.covers (CloudFourRegistrySupport.append CloudFourTree14165.covers (CloudFourRegistrySupport.append CloudFourTree35524.covers (CloudFourRegistrySupport.append CloudFourTree21971.covers (CloudFourRegistrySupport.append CloudFourTree21972.covers (CloudFourRegistrySupport.append CloudFourTree21974.covers (CloudFourRegistrySupport.append CloudFourTree21976.covers (CloudFourRegistrySupport.append CloudFourTree21978.covers (CloudFourTree21977.covers)))))))))))))))))))))))))))))))))))))))))))))))
#print axioms covers
end FifthStrict.CloudFourRegistry0076
