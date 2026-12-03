import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree34275
import Dec03.CloudFourTree32293
import Dec03.CloudFourTree23001
import Dec03.CloudFourTree35526
import Dec03.CloudFourTree14162
import Dec03.CloudFourTree14163
import Dec03.CloudFourTree34269
import Dec03.CloudFourTree34268
import Dec03.CloudFourTree35520
import Dec03.CloudFourTree36952
import Dec03.CloudFourTree36953
import Dec03.CloudFourTree29052
import Dec03.CloudFourTree32232
import Dec03.CloudFourTree23008
import Dec03.CloudFourTree27656
import Dec03.CloudFourTree18071
import Dec03.CloudFourTree30602
import Dec03.CloudFourTree27611
import Dec03.CloudFourTree06280
import Dec03.CloudFourTree06297
import Dec03.CloudFourTree27638
import Dec03.CloudFourTree17190
import Dec03.CloudFourTree27700
import Dec03.CloudFourTree21219
import Dec03.CloudFourTree15584
import Dec03.CloudFourTree15586
import Dec03.CloudFourTree15591
import Dec03.CloudFourTree15600
import Dec03.CloudFourTree08709
import Dec03.CloudFourTree08717
import Dec03.CloudFourTree23262
import Dec03.CloudFourTree23263
import Dec03.CloudFourTree23271
import Dec03.CloudFourTree32391
import Dec03.CloudFourTree30649
import Dec03.CloudFourTree18027
import Dec03.CloudFourTree10570
import Dec03.CloudFourTree11174
import Dec03.CloudFourTree11184
import Dec03.CloudFourTree21203
import Dec03.CloudFourTree27679
import Dec03.CloudFourTree17167
import Dec03.CloudFourTree17168
import Dec03.CloudFourTree17174
import Dec03.CloudFourTree17175
import Dec03.CloudFourTree18044
import Dec03.CloudFourTree18045
import Dec03.CloudFourTree18046
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0052
def cuts : List Cut := CloudFourTree34275.cuts ++ CloudFourTree32293.cuts ++ CloudFourTree23001.cuts ++ CloudFourTree35526.cuts ++ CloudFourTree14162.cuts ++ CloudFourTree14163.cuts ++ CloudFourTree34269.cuts ++ CloudFourTree34268.cuts ++ CloudFourTree35520.cuts ++ CloudFourTree36952.cuts ++ CloudFourTree36953.cuts ++ CloudFourTree29052.cuts ++ CloudFourTree32232.cuts ++ CloudFourTree23008.cuts ++ CloudFourTree27656.cuts ++ CloudFourTree18071.cuts ++ CloudFourTree30602.cuts ++ CloudFourTree27611.cuts ++ CloudFourTree06280.cuts ++ CloudFourTree06297.cuts ++ CloudFourTree27638.cuts ++ CloudFourTree17190.cuts ++ CloudFourTree27700.cuts ++ CloudFourTree21219.cuts ++ CloudFourTree15584.cuts ++ CloudFourTree15586.cuts ++ CloudFourTree15591.cuts ++ CloudFourTree15600.cuts ++ CloudFourTree08709.cuts ++ CloudFourTree08717.cuts ++ CloudFourTree23262.cuts ++ CloudFourTree23263.cuts ++ CloudFourTree23271.cuts ++ CloudFourTree32391.cuts ++ CloudFourTree30649.cuts ++ CloudFourTree18027.cuts ++ CloudFourTree10570.cuts ++ CloudFourTree11174.cuts ++ CloudFourTree11184.cuts ++ CloudFourTree21203.cuts ++ CloudFourTree27679.cuts ++ CloudFourTree17167.cuts ++ CloudFourTree17168.cuts ++ CloudFourTree17174.cuts ++ CloudFourTree17175.cuts ++ CloudFourTree18044.cuts ++ CloudFourTree18045.cuts ++ CloudFourTree18046.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append CloudFourTree34275.covers (CloudFourRegistrySupport.append CloudFourTree32293.covers (CloudFourRegistrySupport.append CloudFourTree23001.covers (CloudFourRegistrySupport.append CloudFourTree35526.covers (CloudFourRegistrySupport.append CloudFourTree14162.covers (CloudFourRegistrySupport.append CloudFourTree14163.covers (CloudFourRegistrySupport.append CloudFourTree34269.covers (CloudFourRegistrySupport.append CloudFourTree34268.covers (CloudFourRegistrySupport.append CloudFourTree35520.covers (CloudFourRegistrySupport.append CloudFourTree36952.covers (CloudFourRegistrySupport.append CloudFourTree36953.covers (CloudFourRegistrySupport.append CloudFourTree29052.covers (CloudFourRegistrySupport.append CloudFourTree32232.covers (CloudFourRegistrySupport.append CloudFourTree23008.covers (CloudFourRegistrySupport.append CloudFourTree27656.covers (CloudFourRegistrySupport.append CloudFourTree18071.covers (CloudFourRegistrySupport.append CloudFourTree30602.covers (CloudFourRegistrySupport.append CloudFourTree27611.covers (CloudFourRegistrySupport.append CloudFourTree06280.covers (CloudFourRegistrySupport.append CloudFourTree06297.covers (CloudFourRegistrySupport.append CloudFourTree27638.covers (CloudFourRegistrySupport.append CloudFourTree17190.covers (CloudFourRegistrySupport.append CloudFourTree27700.covers (CloudFourRegistrySupport.append CloudFourTree21219.covers (CloudFourRegistrySupport.append CloudFourTree15584.covers (CloudFourRegistrySupport.append CloudFourTree15586.covers (CloudFourRegistrySupport.append CloudFourTree15591.covers (CloudFourRegistrySupport.append CloudFourTree15600.covers (CloudFourRegistrySupport.append CloudFourTree08709.covers (CloudFourRegistrySupport.append CloudFourTree08717.covers (CloudFourRegistrySupport.append CloudFourTree23262.covers (CloudFourRegistrySupport.append CloudFourTree23263.covers (CloudFourRegistrySupport.append CloudFourTree23271.covers (CloudFourRegistrySupport.append CloudFourTree32391.covers (CloudFourRegistrySupport.append CloudFourTree30649.covers (CloudFourRegistrySupport.append CloudFourTree18027.covers (CloudFourRegistrySupport.append CloudFourTree10570.covers (CloudFourRegistrySupport.append CloudFourTree11174.covers (CloudFourRegistrySupport.append CloudFourTree11184.covers (CloudFourRegistrySupport.append CloudFourTree21203.covers (CloudFourRegistrySupport.append CloudFourTree27679.covers (CloudFourRegistrySupport.append CloudFourTree17167.covers (CloudFourRegistrySupport.append CloudFourTree17168.covers (CloudFourRegistrySupport.append CloudFourTree17174.covers (CloudFourRegistrySupport.append CloudFourTree17175.covers (CloudFourRegistrySupport.append CloudFourTree18044.covers (CloudFourRegistrySupport.append CloudFourTree18045.covers (CloudFourTree18046.covers)))))))))))))))))))))))))))))))))))))))))))))))
#print axioms covers
end FifthStrict.CloudFourRegistry0052
