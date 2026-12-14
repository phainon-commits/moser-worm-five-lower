import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree18031
import Dec03.CloudFourTree26349
import Dec03.CloudFourTree30639
import Dec03.CloudFourTree30643
import Dec03.CloudFourTree21202
import Dec03.CloudFourTree13165
import Dec03.CloudFourTree29111
import Dec03.CloudFourTree29120
import Dec03.CloudFourTree04741
import Dec03.CloudFourTree09190
import Dec03.CloudFourTree26333
import Dec03.CloudFourTree32338
import Dec03.CloudFourTree32336
import Dec03.CloudFourTree27711
import Dec03.CloudFourTree22900
import Dec03.CloudFourTree00000
import Dec03.CloudFourTree00003
import Dec03.CloudFourTree00004
import Dec03.CloudFourTree00005
import Dec03.CloudFourTree00006
import Dec03.CloudFourTree00008
import Dec03.CloudFourTree00009
import Dec03.CloudFourTree29251
import Dec03.CloudFourTree27786
import Dec03.CloudFourTree26404
import Dec03.CloudFourTree29241
import Dec03.CloudFourTree21890
import Dec03.CloudFourTree29255
import Dec03.CloudFourTree08129
import Dec03.CloudFourTree08133
import Dec03.CloudFourTree10652
import Dec03.CloudFourTree10656
import Dec03.CloudFourTree10657
import Dec03.CloudFourTree14115
import Dec03.CloudFourTree21260
import Dec03.CloudFourTree10644
import Dec03.CloudFourTree02500
import Dec03.CloudFourTree27774
import Dec03.CloudFourTree11191
import Dec03.CloudFourTree21268
import Dec03.CloudFourTree19105
import Dec03.CloudFourTree35339
import Dec03.CloudFourTree35361
import Dec03.CloudFourTree32521
import Dec03.CloudFourTree21272
import Dec03.CloudFourTree30739
import Dec03.CloudFourTree27797
import Dec03.CloudFourTree32489
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0053
def cuts : List Cut := CloudFourTree18031.cuts ++ CloudFourTree26349.cuts ++ CloudFourTree30639.cuts ++ CloudFourTree30643.cuts ++ CloudFourTree21202.cuts ++ CloudFourTree13165.cuts ++ CloudFourTree29111.cuts ++ CloudFourTree29120.cuts ++ CloudFourTree04741.cuts ++ CloudFourTree09190.cuts ++ CloudFourTree26333.cuts ++ CloudFourTree32338.cuts ++ CloudFourTree32336.cuts ++ CloudFourTree27711.cuts ++ CloudFourTree22900.cuts ++ CloudFourTree00000.cuts ++ CloudFourTree00003.cuts ++ CloudFourTree00004.cuts ++ CloudFourTree00005.cuts ++ CloudFourTree00006.cuts ++ CloudFourTree00008.cuts ++ CloudFourTree00009.cuts ++ CloudFourTree29251.cuts ++ CloudFourTree27786.cuts ++ CloudFourTree26404.cuts ++ CloudFourTree29241.cuts ++ CloudFourTree21890.cuts ++ CloudFourTree29255.cuts ++ CloudFourTree08129.cuts ++ CloudFourTree08133.cuts ++ CloudFourTree10652.cuts ++ CloudFourTree10656.cuts ++ CloudFourTree10657.cuts ++ CloudFourTree14115.cuts ++ CloudFourTree21260.cuts ++ CloudFourTree10644.cuts ++ CloudFourTree02500.cuts ++ CloudFourTree27774.cuts ++ CloudFourTree11191.cuts ++ CloudFourTree21268.cuts ++ CloudFourTree19105.cuts ++ CloudFourTree35339.cuts ++ CloudFourTree35361.cuts ++ CloudFourTree32521.cuts ++ CloudFourTree21272.cuts ++ CloudFourTree30739.cuts ++ CloudFourTree27797.cuts ++ CloudFourTree32489.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourTree18031.covers) CloudFourTree26349.covers) CloudFourTree30639.covers) CloudFourTree30643.covers) CloudFourTree21202.covers) CloudFourTree13165.covers) CloudFourTree29111.covers) CloudFourTree29120.covers) CloudFourTree04741.covers) CloudFourTree09190.covers) CloudFourTree26333.covers) CloudFourTree32338.covers) CloudFourTree32336.covers) CloudFourTree27711.covers) CloudFourTree22900.covers) CloudFourTree00000.covers) CloudFourTree00003.covers) CloudFourTree00004.covers) CloudFourTree00005.covers) CloudFourTree00006.covers) CloudFourTree00008.covers) CloudFourTree00009.covers) CloudFourTree29251.covers) CloudFourTree27786.covers) CloudFourTree26404.covers) CloudFourTree29241.covers) CloudFourTree21890.covers) CloudFourTree29255.covers) CloudFourTree08129.covers) CloudFourTree08133.covers) CloudFourTree10652.covers) CloudFourTree10656.covers) CloudFourTree10657.covers) CloudFourTree14115.covers) CloudFourTree21260.covers) CloudFourTree10644.covers) CloudFourTree02500.covers) CloudFourTree27774.covers) CloudFourTree11191.covers) CloudFourTree21268.covers) CloudFourTree19105.covers) CloudFourTree35339.covers) CloudFourTree35361.covers) CloudFourTree32521.covers) CloudFourTree21272.covers) CloudFourTree30739.covers) CloudFourTree27797.covers) CloudFourTree32489.covers
#print axioms covers
end FifthStrict.CloudFourRegistry0053
