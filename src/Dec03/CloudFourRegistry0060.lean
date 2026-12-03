import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree32903
import Dec03.CloudFourTree07904
import Dec03.CloudFourTree19395
import Dec03.CloudFourTree06222
import Dec03.CloudFourTree31187
import Dec03.CloudFourTree18421
import Dec03.CloudFourTree17438
import Dec03.CloudFourTree34598
import Dec03.CloudFourTree15830
import Dec03.CloudFourTree21915
import Dec03.CloudFourTree21917
import Dec03.CloudFourTree21923
import Dec03.CloudFourTree21931
import Dec03.CloudFourTree21932
import Dec03.CloudFourTree35404
import Dec03.CloudFourTree35386
import Dec03.CloudFourTree31170
import Dec03.CloudFourTree22707
import Dec03.CloudFourTree35572
import Dec03.CloudFourTree20464
import Dec03.CloudFourTree23024
import Dec03.CloudFourTree23029
import Dec03.CloudFourTree23025
import Dec03.CloudFourTree23030
import Dec03.CloudFourTree26799
import Dec03.CloudFourTree23284
import Dec03.CloudFourTree35540
import Dec03.CloudFourTree35491
import Dec03.CloudFourTree35545
import Dec03.CloudFourTree31301
import Dec03.CloudFourTree26815
import Dec03.CloudFourTree35555
import Dec03.CloudFourTree35556
import Dec03.CloudFourTree36474
import Dec03.CloudFourTree36562
import Dec03.CloudFourTree35373
import Dec03.CloudFourTree08340
import Dec03.CloudFourTree08341
import Dec03.CloudFourTree08342
import Dec03.CloudFourTree08368
import Dec03.CloudFourTree08371
import Dec03.CloudFourTree08372
import Dec03.CloudFourTree15168
import Dec03.CloudFourTree15170
import Dec03.CloudFourTree14135
import Dec03.CloudFourTree15169
import Dec03.CloudFourTree15171
import Dec03.CloudFourTree15173
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0060
def cuts : List Cut := CloudFourTree32903.cuts ++ CloudFourTree07904.cuts ++ CloudFourTree19395.cuts ++ CloudFourTree06222.cuts ++ CloudFourTree31187.cuts ++ CloudFourTree18421.cuts ++ CloudFourTree17438.cuts ++ CloudFourTree34598.cuts ++ CloudFourTree15830.cuts ++ CloudFourTree21915.cuts ++ CloudFourTree21917.cuts ++ CloudFourTree21923.cuts ++ CloudFourTree21931.cuts ++ CloudFourTree21932.cuts ++ CloudFourTree35404.cuts ++ CloudFourTree35386.cuts ++ CloudFourTree31170.cuts ++ CloudFourTree22707.cuts ++ CloudFourTree35572.cuts ++ CloudFourTree20464.cuts ++ CloudFourTree23024.cuts ++ CloudFourTree23029.cuts ++ CloudFourTree23025.cuts ++ CloudFourTree23030.cuts ++ CloudFourTree26799.cuts ++ CloudFourTree23284.cuts ++ CloudFourTree35540.cuts ++ CloudFourTree35491.cuts ++ CloudFourTree35545.cuts ++ CloudFourTree31301.cuts ++ CloudFourTree26815.cuts ++ CloudFourTree35555.cuts ++ CloudFourTree35556.cuts ++ CloudFourTree36474.cuts ++ CloudFourTree36562.cuts ++ CloudFourTree35373.cuts ++ CloudFourTree08340.cuts ++ CloudFourTree08341.cuts ++ CloudFourTree08342.cuts ++ CloudFourTree08368.cuts ++ CloudFourTree08371.cuts ++ CloudFourTree08372.cuts ++ CloudFourTree15168.cuts ++ CloudFourTree15170.cuts ++ CloudFourTree14135.cuts ++ CloudFourTree15169.cuts ++ CloudFourTree15171.cuts ++ CloudFourTree15173.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append CloudFourTree32903.covers (CloudFourRegistrySupport.append CloudFourTree07904.covers (CloudFourRegistrySupport.append CloudFourTree19395.covers (CloudFourRegistrySupport.append CloudFourTree06222.covers (CloudFourRegistrySupport.append CloudFourTree31187.covers (CloudFourRegistrySupport.append CloudFourTree18421.covers (CloudFourRegistrySupport.append CloudFourTree17438.covers (CloudFourRegistrySupport.append CloudFourTree34598.covers (CloudFourRegistrySupport.append CloudFourTree15830.covers (CloudFourRegistrySupport.append CloudFourTree21915.covers (CloudFourRegistrySupport.append CloudFourTree21917.covers (CloudFourRegistrySupport.append CloudFourTree21923.covers (CloudFourRegistrySupport.append CloudFourTree21931.covers (CloudFourRegistrySupport.append CloudFourTree21932.covers (CloudFourRegistrySupport.append CloudFourTree35404.covers (CloudFourRegistrySupport.append CloudFourTree35386.covers (CloudFourRegistrySupport.append CloudFourTree31170.covers (CloudFourRegistrySupport.append CloudFourTree22707.covers (CloudFourRegistrySupport.append CloudFourTree35572.covers (CloudFourRegistrySupport.append CloudFourTree20464.covers (CloudFourRegistrySupport.append CloudFourTree23024.covers (CloudFourRegistrySupport.append CloudFourTree23029.covers (CloudFourRegistrySupport.append CloudFourTree23025.covers (CloudFourRegistrySupport.append CloudFourTree23030.covers (CloudFourRegistrySupport.append CloudFourTree26799.covers (CloudFourRegistrySupport.append CloudFourTree23284.covers (CloudFourRegistrySupport.append CloudFourTree35540.covers (CloudFourRegistrySupport.append CloudFourTree35491.covers (CloudFourRegistrySupport.append CloudFourTree35545.covers (CloudFourRegistrySupport.append CloudFourTree31301.covers (CloudFourRegistrySupport.append CloudFourTree26815.covers (CloudFourRegistrySupport.append CloudFourTree35555.covers (CloudFourRegistrySupport.append CloudFourTree35556.covers (CloudFourRegistrySupport.append CloudFourTree36474.covers (CloudFourRegistrySupport.append CloudFourTree36562.covers (CloudFourRegistrySupport.append CloudFourTree35373.covers (CloudFourRegistrySupport.append CloudFourTree08340.covers (CloudFourRegistrySupport.append CloudFourTree08341.covers (CloudFourRegistrySupport.append CloudFourTree08342.covers (CloudFourRegistrySupport.append CloudFourTree08368.covers (CloudFourRegistrySupport.append CloudFourTree08371.covers (CloudFourRegistrySupport.append CloudFourTree08372.covers (CloudFourRegistrySupport.append CloudFourTree15168.covers (CloudFourRegistrySupport.append CloudFourTree15170.covers (CloudFourRegistrySupport.append CloudFourTree14135.covers (CloudFourRegistrySupport.append CloudFourTree15169.covers (CloudFourRegistrySupport.append CloudFourTree15171.covers (CloudFourTree15173.covers)))))))))))))))))))))))))))))))))))))))))))))))
#print axioms covers
end FifthStrict.CloudFourRegistry0060
