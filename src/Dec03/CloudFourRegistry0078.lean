import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree36536
import Dec03.CloudFourTree14281
import Dec03.CloudFourTree35928
import Dec03.CloudFourTree35940
import Dec03.CloudFourTree35963
import Dec03.CloudFourTree36111
import Dec03.CloudFourTree22799
import Dec03.CloudFourTree22800
import Dec03.CloudFourTree22213
import Dec03.CloudFourTree22220
import Dec03.CloudFourTree22221
import Dec03.CloudFourTree14473
import Dec03.CloudFourTree14298
import Dec03.CloudFourTree14919
import Dec03.CloudFourTree14184
import Dec03.CloudFourTree14199
import Dec03.CloudFourTree35684
import Dec03.CloudFourTree35685
import Dec03.CloudFourTree36648
import Dec03.CloudFourTree36649
import Dec03.CloudFourTree15024
import Dec03.CloudFourTree36759
import Dec03.CloudFourTree14337
import Dec03.CloudFourTree14344
import Dec03.CloudFourTree14356
import Dec03.CloudFourTree14388
import Dec03.CloudFourTree14390
import Dec03.CloudFourTree14306
import Dec03.CloudFourTree14313
import Dec03.CloudFourTree14314
import Dec03.CloudFourTree14430
import Dec03.CloudFourTree14439
import Dec03.CloudFourTree14440
import Dec03.CloudFourTree14450
import Dec03.CloudFourTree14453
import Dec03.CloudFourTree14461
import Dec03.CloudFourTree14468
import Dec03.CloudFourTree15031
import Dec03.CloudFourTree15032
import Dec03.CloudFourTree15103
import Dec03.CloudFourTree22375
import Dec03.CloudFourTree22377
import Dec03.CloudFourTree36960
import Dec03.CloudFourTree36961
import Dec03.CloudFourTree15162
import Dec03.CloudFourTree15163
import Dec03.CloudFourTree21947
import Dec03.CloudFourTree36539
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0078
def cuts : List Cut := CloudFourTree36536.cuts ++ CloudFourTree14281.cuts ++ CloudFourTree35928.cuts ++ CloudFourTree35940.cuts ++ CloudFourTree35963.cuts ++ CloudFourTree36111.cuts ++ CloudFourTree22799.cuts ++ CloudFourTree22800.cuts ++ CloudFourTree22213.cuts ++ CloudFourTree22220.cuts ++ CloudFourTree22221.cuts ++ CloudFourTree14473.cuts ++ CloudFourTree14298.cuts ++ CloudFourTree14919.cuts ++ CloudFourTree14184.cuts ++ CloudFourTree14199.cuts ++ CloudFourTree35684.cuts ++ CloudFourTree35685.cuts ++ CloudFourTree36648.cuts ++ CloudFourTree36649.cuts ++ CloudFourTree15024.cuts ++ CloudFourTree36759.cuts ++ CloudFourTree14337.cuts ++ CloudFourTree14344.cuts ++ CloudFourTree14356.cuts ++ CloudFourTree14388.cuts ++ CloudFourTree14390.cuts ++ CloudFourTree14306.cuts ++ CloudFourTree14313.cuts ++ CloudFourTree14314.cuts ++ CloudFourTree14430.cuts ++ CloudFourTree14439.cuts ++ CloudFourTree14440.cuts ++ CloudFourTree14450.cuts ++ CloudFourTree14453.cuts ++ CloudFourTree14461.cuts ++ CloudFourTree14468.cuts ++ CloudFourTree15031.cuts ++ CloudFourTree15032.cuts ++ CloudFourTree15103.cuts ++ CloudFourTree22375.cuts ++ CloudFourTree22377.cuts ++ CloudFourTree36960.cuts ++ CloudFourTree36961.cuts ++ CloudFourTree15162.cuts ++ CloudFourTree15163.cuts ++ CloudFourTree21947.cuts ++ CloudFourTree36539.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append CloudFourTree36536.covers (CloudFourRegistrySupport.append CloudFourTree14281.covers (CloudFourRegistrySupport.append CloudFourTree35928.covers (CloudFourRegistrySupport.append CloudFourTree35940.covers (CloudFourRegistrySupport.append CloudFourTree35963.covers (CloudFourRegistrySupport.append CloudFourTree36111.covers (CloudFourRegistrySupport.append CloudFourTree22799.covers (CloudFourRegistrySupport.append CloudFourTree22800.covers (CloudFourRegistrySupport.append CloudFourTree22213.covers (CloudFourRegistrySupport.append CloudFourTree22220.covers (CloudFourRegistrySupport.append CloudFourTree22221.covers (CloudFourRegistrySupport.append CloudFourTree14473.covers (CloudFourRegistrySupport.append CloudFourTree14298.covers (CloudFourRegistrySupport.append CloudFourTree14919.covers (CloudFourRegistrySupport.append CloudFourTree14184.covers (CloudFourRegistrySupport.append CloudFourTree14199.covers (CloudFourRegistrySupport.append CloudFourTree35684.covers (CloudFourRegistrySupport.append CloudFourTree35685.covers (CloudFourRegistrySupport.append CloudFourTree36648.covers (CloudFourRegistrySupport.append CloudFourTree36649.covers (CloudFourRegistrySupport.append CloudFourTree15024.covers (CloudFourRegistrySupport.append CloudFourTree36759.covers (CloudFourRegistrySupport.append CloudFourTree14337.covers (CloudFourRegistrySupport.append CloudFourTree14344.covers (CloudFourRegistrySupport.append CloudFourTree14356.covers (CloudFourRegistrySupport.append CloudFourTree14388.covers (CloudFourRegistrySupport.append CloudFourTree14390.covers (CloudFourRegistrySupport.append CloudFourTree14306.covers (CloudFourRegistrySupport.append CloudFourTree14313.covers (CloudFourRegistrySupport.append CloudFourTree14314.covers (CloudFourRegistrySupport.append CloudFourTree14430.covers (CloudFourRegistrySupport.append CloudFourTree14439.covers (CloudFourRegistrySupport.append CloudFourTree14440.covers (CloudFourRegistrySupport.append CloudFourTree14450.covers (CloudFourRegistrySupport.append CloudFourTree14453.covers (CloudFourRegistrySupport.append CloudFourTree14461.covers (CloudFourRegistrySupport.append CloudFourTree14468.covers (CloudFourRegistrySupport.append CloudFourTree15031.covers (CloudFourRegistrySupport.append CloudFourTree15032.covers (CloudFourRegistrySupport.append CloudFourTree15103.covers (CloudFourRegistrySupport.append CloudFourTree22375.covers (CloudFourRegistrySupport.append CloudFourTree22377.covers (CloudFourRegistrySupport.append CloudFourTree36960.covers (CloudFourRegistrySupport.append CloudFourTree36961.covers (CloudFourRegistrySupport.append CloudFourTree15162.covers (CloudFourRegistrySupport.append CloudFourTree15163.covers (CloudFourRegistrySupport.append CloudFourTree21947.covers (CloudFourTree36539.covers)))))))))))))))))))))))))))))))))))))))))))))))
#print axioms covers
end FifthStrict.CloudFourRegistry0078
