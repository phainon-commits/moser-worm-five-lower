import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree14120
import Dec03.CloudFourTree21933
import Dec03.CloudFourTree22854
import Dec03.CloudFourTree22855
import Dec03.CloudFourTree15181
import Dec03.CloudFourTree15182
import Dec03.CloudFourTree15183
import Dec03.CloudFourTree15176
import Dec03.CloudFourTree15177
import Dec03.CloudFourTree15178
import Dec03.CloudFourTree22859
import Dec03.CloudFourTree36988
import Dec03.CloudFourTree15199
import Dec03.CloudFourTree15198
import Dec03.CloudFourTree15200
import Dec03.CloudFourTree15201
import Dec03.CloudFourTree36971
import Dec03.CloudFourTree36993
import Dec03.CloudFourTree36995
import Dec03.CloudFourTree36996
import Dec03.CloudFourTree36997
import Dec03.CloudFourTree36998
import Dec03.CloudFourTree36999
import Dec03.CloudFourTree37003
import Dec03.CloudFourTree15186
import Dec03.CloudFourTree15194
import Dec03.CloudFourTree22857
import Dec03.CloudFourTree22858
import Dec03.CloudFourTree15184
import Dec03.CloudFourTree15185
import Dec03.CloudFourTree15196
import Dec03.CloudFourTree15197
import Dec03.CloudFourTree15217
import Dec03.CloudFourTree15218
import Dec03.CloudFourTree15219
import Dec03.CloudFourTree15225
import Dec03.CloudFourTree15195
import Dec03.CloudFourTree22861
import Dec03.CloudFourTree22862
import Dec03.CloudFourTree35376
import Dec03.CloudFourTree35377
import Dec03.CloudFourTree35378
import Dec03.CloudFourTree36949
import Dec03.CloudFourTree22860
import Dec03.CloudFourTree36571
import Dec03.CloudFourTree21881
import Dec03.CloudFourTree21882
import Dec03.CloudFourTree21883
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0083
def cuts : List Cut := CloudFourTree14120.cuts ++ CloudFourTree21933.cuts ++ CloudFourTree22854.cuts ++ CloudFourTree22855.cuts ++ CloudFourTree15181.cuts ++ CloudFourTree15182.cuts ++ CloudFourTree15183.cuts ++ CloudFourTree15176.cuts ++ CloudFourTree15177.cuts ++ CloudFourTree15178.cuts ++ CloudFourTree22859.cuts ++ CloudFourTree36988.cuts ++ CloudFourTree15199.cuts ++ CloudFourTree15198.cuts ++ CloudFourTree15200.cuts ++ CloudFourTree15201.cuts ++ CloudFourTree36971.cuts ++ CloudFourTree36993.cuts ++ CloudFourTree36995.cuts ++ CloudFourTree36996.cuts ++ CloudFourTree36997.cuts ++ CloudFourTree36998.cuts ++ CloudFourTree36999.cuts ++ CloudFourTree37003.cuts ++ CloudFourTree15186.cuts ++ CloudFourTree15194.cuts ++ CloudFourTree22857.cuts ++ CloudFourTree22858.cuts ++ CloudFourTree15184.cuts ++ CloudFourTree15185.cuts ++ CloudFourTree15196.cuts ++ CloudFourTree15197.cuts ++ CloudFourTree15217.cuts ++ CloudFourTree15218.cuts ++ CloudFourTree15219.cuts ++ CloudFourTree15225.cuts ++ CloudFourTree15195.cuts ++ CloudFourTree22861.cuts ++ CloudFourTree22862.cuts ++ CloudFourTree35376.cuts ++ CloudFourTree35377.cuts ++ CloudFourTree35378.cuts ++ CloudFourTree36949.cuts ++ CloudFourTree22860.cuts ++ CloudFourTree36571.cuts ++ CloudFourTree21881.cuts ++ CloudFourTree21882.cuts ++ CloudFourTree21883.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append CloudFourTree14120.covers (CloudFourRegistrySupport.append CloudFourTree21933.covers (CloudFourRegistrySupport.append CloudFourTree22854.covers (CloudFourRegistrySupport.append CloudFourTree22855.covers (CloudFourRegistrySupport.append CloudFourTree15181.covers (CloudFourRegistrySupport.append CloudFourTree15182.covers (CloudFourRegistrySupport.append CloudFourTree15183.covers (CloudFourRegistrySupport.append CloudFourTree15176.covers (CloudFourRegistrySupport.append CloudFourTree15177.covers (CloudFourRegistrySupport.append CloudFourTree15178.covers (CloudFourRegistrySupport.append CloudFourTree22859.covers (CloudFourRegistrySupport.append CloudFourTree36988.covers (CloudFourRegistrySupport.append CloudFourTree15199.covers (CloudFourRegistrySupport.append CloudFourTree15198.covers (CloudFourRegistrySupport.append CloudFourTree15200.covers (CloudFourRegistrySupport.append CloudFourTree15201.covers (CloudFourRegistrySupport.append CloudFourTree36971.covers (CloudFourRegistrySupport.append CloudFourTree36993.covers (CloudFourRegistrySupport.append CloudFourTree36995.covers (CloudFourRegistrySupport.append CloudFourTree36996.covers (CloudFourRegistrySupport.append CloudFourTree36997.covers (CloudFourRegistrySupport.append CloudFourTree36998.covers (CloudFourRegistrySupport.append CloudFourTree36999.covers (CloudFourRegistrySupport.append CloudFourTree37003.covers (CloudFourRegistrySupport.append CloudFourTree15186.covers (CloudFourRegistrySupport.append CloudFourTree15194.covers (CloudFourRegistrySupport.append CloudFourTree22857.covers (CloudFourRegistrySupport.append CloudFourTree22858.covers (CloudFourRegistrySupport.append CloudFourTree15184.covers (CloudFourRegistrySupport.append CloudFourTree15185.covers (CloudFourRegistrySupport.append CloudFourTree15196.covers (CloudFourRegistrySupport.append CloudFourTree15197.covers (CloudFourRegistrySupport.append CloudFourTree15217.covers (CloudFourRegistrySupport.append CloudFourTree15218.covers (CloudFourRegistrySupport.append CloudFourTree15219.covers (CloudFourRegistrySupport.append CloudFourTree15225.covers (CloudFourRegistrySupport.append CloudFourTree15195.covers (CloudFourRegistrySupport.append CloudFourTree22861.covers (CloudFourRegistrySupport.append CloudFourTree22862.covers (CloudFourRegistrySupport.append CloudFourTree35376.covers (CloudFourRegistrySupport.append CloudFourTree35377.covers (CloudFourRegistrySupport.append CloudFourTree35378.covers (CloudFourRegistrySupport.append CloudFourTree36949.covers (CloudFourRegistrySupport.append CloudFourTree22860.covers (CloudFourRegistrySupport.append CloudFourTree36571.covers (CloudFourRegistrySupport.append CloudFourTree21881.covers (CloudFourRegistrySupport.append CloudFourTree21882.covers (CloudFourTree21883.covers)))))))))))))))))))))))))))))))))))))))))))))))
#print axioms covers
end FifthStrict.CloudFourRegistry0083
