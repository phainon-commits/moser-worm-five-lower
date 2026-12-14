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
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourTree36536.covers) CloudFourTree14281.covers) CloudFourTree35928.covers) CloudFourTree35940.covers) CloudFourTree35963.covers) CloudFourTree36111.covers) CloudFourTree22799.covers) CloudFourTree22800.covers) CloudFourTree22213.covers) CloudFourTree22220.covers) CloudFourTree22221.covers) CloudFourTree14473.covers) CloudFourTree14298.covers) CloudFourTree14919.covers) CloudFourTree14184.covers) CloudFourTree14199.covers) CloudFourTree35684.covers) CloudFourTree35685.covers) CloudFourTree36648.covers) CloudFourTree36649.covers) CloudFourTree15024.covers) CloudFourTree36759.covers) CloudFourTree14337.covers) CloudFourTree14344.covers) CloudFourTree14356.covers) CloudFourTree14388.covers) CloudFourTree14390.covers) CloudFourTree14306.covers) CloudFourTree14313.covers) CloudFourTree14314.covers) CloudFourTree14430.covers) CloudFourTree14439.covers) CloudFourTree14440.covers) CloudFourTree14450.covers) CloudFourTree14453.covers) CloudFourTree14461.covers) CloudFourTree14468.covers) CloudFourTree15031.covers) CloudFourTree15032.covers) CloudFourTree15103.covers) CloudFourTree22375.covers) CloudFourTree22377.covers) CloudFourTree36960.covers) CloudFourTree36961.covers) CloudFourTree15162.covers) CloudFourTree15163.covers) CloudFourTree21947.covers) CloudFourTree36539.covers
#print axioms covers
end FifthStrict.CloudFourRegistry0078
