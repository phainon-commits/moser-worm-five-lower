import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree15187
import Dec03.CloudFourTree15189
import Dec03.CloudFourTree15190
import Dec03.CloudFourTree15191
import Dec03.CloudFourTree15192
import Dec03.CloudFourTree36974
import Dec03.CloudFourTree36975
import Dec03.CloudFourTree36977
import Dec03.CloudFourTree36978
import Dec03.CloudFourTree25865
import Dec03.CloudFourTree23285
import Dec03.CloudFourTree17800
import Dec03.CloudFourTree28620
import Dec03.CloudFourTree19694
import Dec03.CloudFourTree15377
import Dec03.CloudFourTree08197
import Dec03.CloudFourTree02815
import Dec03.CloudFourTree15394
import Dec03.CloudFourTree09000
import Dec03.CloudFourTree16188
import Dec03.CloudFourTree20710
import Dec03.CloudFourTree07436
import Dec03.CloudFourTree06534
import Dec03.CloudFourTree03390
import Dec03.CloudFourTree03402
import Dec03.CloudFourTree30109
import Dec03.CloudFourTree12456
import Dec03.CloudFourTree16915
import Dec03.CloudFourTree27238
import Dec03.CloudFourTree27267
import Dec03.CloudFourTree27268
import Dec03.CloudFourTree25911
import Dec03.CloudFourTree28652
import Dec03.CloudFourTree20742
import Dec03.CloudFourTree15413
import Dec03.CloudFourTree25966
import Dec03.CloudFourTree19755
import Dec03.CloudFourTree18796
import Dec03.CloudFourTree06436
import Dec03.CloudFourTree06440
import Dec03.CloudFourTree34979
import Dec03.CloudFourTree04338
import Dec03.CloudFourTree21894
import Dec03.CloudFourTree21895
import Dec03.CloudFourTree18807
import Dec03.CloudFourTree33656
import Dec03.CloudFourTree20810
import Dec03.CloudFourTree19766
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0067
def cuts : List Cut := CloudFourTree15187.cuts ++ CloudFourTree15189.cuts ++ CloudFourTree15190.cuts ++ CloudFourTree15191.cuts ++ CloudFourTree15192.cuts ++ CloudFourTree36974.cuts ++ CloudFourTree36975.cuts ++ CloudFourTree36977.cuts ++ CloudFourTree36978.cuts ++ CloudFourTree25865.cuts ++ CloudFourTree23285.cuts ++ CloudFourTree17800.cuts ++ CloudFourTree28620.cuts ++ CloudFourTree19694.cuts ++ CloudFourTree15377.cuts ++ CloudFourTree08197.cuts ++ CloudFourTree02815.cuts ++ CloudFourTree15394.cuts ++ CloudFourTree09000.cuts ++ CloudFourTree16188.cuts ++ CloudFourTree20710.cuts ++ CloudFourTree07436.cuts ++ CloudFourTree06534.cuts ++ CloudFourTree03390.cuts ++ CloudFourTree03402.cuts ++ CloudFourTree30109.cuts ++ CloudFourTree12456.cuts ++ CloudFourTree16915.cuts ++ CloudFourTree27238.cuts ++ CloudFourTree27267.cuts ++ CloudFourTree27268.cuts ++ CloudFourTree25911.cuts ++ CloudFourTree28652.cuts ++ CloudFourTree20742.cuts ++ CloudFourTree15413.cuts ++ CloudFourTree25966.cuts ++ CloudFourTree19755.cuts ++ CloudFourTree18796.cuts ++ CloudFourTree06436.cuts ++ CloudFourTree06440.cuts ++ CloudFourTree34979.cuts ++ CloudFourTree04338.cuts ++ CloudFourTree21894.cuts ++ CloudFourTree21895.cuts ++ CloudFourTree18807.cuts ++ CloudFourTree33656.cuts ++ CloudFourTree20810.cuts ++ CloudFourTree19766.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourTree15187.covers) CloudFourTree15189.covers) CloudFourTree15190.covers) CloudFourTree15191.covers) CloudFourTree15192.covers) CloudFourTree36974.covers) CloudFourTree36975.covers) CloudFourTree36977.covers) CloudFourTree36978.covers) CloudFourTree25865.covers) CloudFourTree23285.covers) CloudFourTree17800.covers) CloudFourTree28620.covers) CloudFourTree19694.covers) CloudFourTree15377.covers) CloudFourTree08197.covers) CloudFourTree02815.covers) CloudFourTree15394.covers) CloudFourTree09000.covers) CloudFourTree16188.covers) CloudFourTree20710.covers) CloudFourTree07436.covers) CloudFourTree06534.covers) CloudFourTree03390.covers) CloudFourTree03402.covers) CloudFourTree30109.covers) CloudFourTree12456.covers) CloudFourTree16915.covers) CloudFourTree27238.covers) CloudFourTree27267.covers) CloudFourTree27268.covers) CloudFourTree25911.covers) CloudFourTree28652.covers) CloudFourTree20742.covers) CloudFourTree15413.covers) CloudFourTree25966.covers) CloudFourTree19755.covers) CloudFourTree18796.covers) CloudFourTree06436.covers) CloudFourTree06440.covers) CloudFourTree34979.covers) CloudFourTree04338.covers) CloudFourTree21894.covers) CloudFourTree21895.covers) CloudFourTree18807.covers) CloudFourTree33656.covers) CloudFourTree20810.covers) CloudFourTree19766.covers
#print axioms covers
end FifthStrict.CloudFourRegistry0067
