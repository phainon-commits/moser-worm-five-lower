import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree22738
import Dec03.CloudFourTree36558
import Dec03.CloudFourTree14273
import Dec03.CloudFourTree14274
import Dec03.CloudFourTree14275
import Dec03.CloudFourTree14277
import Dec03.CloudFourTree14279
import Dec03.CloudFourTree14283
import Dec03.CloudFourTree14289
import Dec03.CloudFourTree23372
import Dec03.CloudFourTree23395
import Dec03.CloudFourTree23401
import Dec03.CloudFourTree23411
import Dec03.CloudFourTree23413
import Dec03.CloudFourTree23415
import Dec03.CloudFourTree23417
import Dec03.CloudFourTree35921
import Dec03.CloudFourTree35922
import Dec03.CloudFourTree35923
import Dec03.CloudFourTree35924
import Dec03.CloudFourTree35925
import Dec03.CloudFourTree35926
import Dec03.CloudFourTree35927
import Dec03.CloudFourTree35930
import Dec03.CloudFourTree35932
import Dec03.CloudFourTree35933
import Dec03.CloudFourTree35935
import Dec03.CloudFourTree35936
import Dec03.CloudFourTree35937
import Dec03.CloudFourTree35938
import Dec03.CloudFourTree35939
import Dec03.CloudFourTree35950
import Dec03.CloudFourTree35958
import Dec03.CloudFourTree35971
import Dec03.CloudFourTree35972
import Dec03.CloudFourTree35973
import Dec03.CloudFourTree35974
import Dec03.CloudFourTree35976
import Dec03.CloudFourTree35977
import Dec03.CloudFourTree35987
import Dec03.CloudFourTree37222
import Dec03.CloudFourTree37238
import Dec03.CloudFourTree37263
import Dec03.CloudFourTree37274
import Dec03.CloudFourTree37327
import Dec03.CloudFourTree37722
import Dec03.CloudFourTree37723
import Dec03.CloudFourTree37724
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0055
def cuts : List Cut := CloudFourTree22738.cuts ++ CloudFourTree36558.cuts ++ CloudFourTree14273.cuts ++ CloudFourTree14274.cuts ++ CloudFourTree14275.cuts ++ CloudFourTree14277.cuts ++ CloudFourTree14279.cuts ++ CloudFourTree14283.cuts ++ CloudFourTree14289.cuts ++ CloudFourTree23372.cuts ++ CloudFourTree23395.cuts ++ CloudFourTree23401.cuts ++ CloudFourTree23411.cuts ++ CloudFourTree23413.cuts ++ CloudFourTree23415.cuts ++ CloudFourTree23417.cuts ++ CloudFourTree35921.cuts ++ CloudFourTree35922.cuts ++ CloudFourTree35923.cuts ++ CloudFourTree35924.cuts ++ CloudFourTree35925.cuts ++ CloudFourTree35926.cuts ++ CloudFourTree35927.cuts ++ CloudFourTree35930.cuts ++ CloudFourTree35932.cuts ++ CloudFourTree35933.cuts ++ CloudFourTree35935.cuts ++ CloudFourTree35936.cuts ++ CloudFourTree35937.cuts ++ CloudFourTree35938.cuts ++ CloudFourTree35939.cuts ++ CloudFourTree35950.cuts ++ CloudFourTree35958.cuts ++ CloudFourTree35971.cuts ++ CloudFourTree35972.cuts ++ CloudFourTree35973.cuts ++ CloudFourTree35974.cuts ++ CloudFourTree35976.cuts ++ CloudFourTree35977.cuts ++ CloudFourTree35987.cuts ++ CloudFourTree37222.cuts ++ CloudFourTree37238.cuts ++ CloudFourTree37263.cuts ++ CloudFourTree37274.cuts ++ CloudFourTree37327.cuts ++ CloudFourTree37722.cuts ++ CloudFourTree37723.cuts ++ CloudFourTree37724.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourTree22738.covers) CloudFourTree36558.covers) CloudFourTree14273.covers) CloudFourTree14274.covers) CloudFourTree14275.covers) CloudFourTree14277.covers) CloudFourTree14279.covers) CloudFourTree14283.covers) CloudFourTree14289.covers) CloudFourTree23372.covers) CloudFourTree23395.covers) CloudFourTree23401.covers) CloudFourTree23411.covers) CloudFourTree23413.covers) CloudFourTree23415.covers) CloudFourTree23417.covers) CloudFourTree35921.covers) CloudFourTree35922.covers) CloudFourTree35923.covers) CloudFourTree35924.covers) CloudFourTree35925.covers) CloudFourTree35926.covers) CloudFourTree35927.covers) CloudFourTree35930.covers) CloudFourTree35932.covers) CloudFourTree35933.covers) CloudFourTree35935.covers) CloudFourTree35936.covers) CloudFourTree35937.covers) CloudFourTree35938.covers) CloudFourTree35939.covers) CloudFourTree35950.covers) CloudFourTree35958.covers) CloudFourTree35971.covers) CloudFourTree35972.covers) CloudFourTree35973.covers) CloudFourTree35974.covers) CloudFourTree35976.covers) CloudFourTree35977.covers) CloudFourTree35987.covers) CloudFourTree37222.covers) CloudFourTree37238.covers) CloudFourTree37263.covers) CloudFourTree37274.covers) CloudFourTree37327.covers) CloudFourTree37722.covers) CloudFourTree37723.covers) CloudFourTree37724.covers
#print axioms covers
end FifthStrict.CloudFourRegistry0055
