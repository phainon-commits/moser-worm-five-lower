import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree18887
import Dec03.CloudFourTree35290
import Dec03.CloudFourTree32118
import Dec03.CloudFourTree30480
import Dec03.CloudFourTree22886
import Dec03.CloudFourTree22887
import Dec03.CloudFourTree22888
import Dec03.CloudFourTree22894
import Dec03.CloudFourTree22896
import Dec03.CloudFourTree22897
import Dec03.CloudFourTree22898
import Dec03.CloudFourTree22899
import Dec03.CloudFourTree22904
import Dec03.CloudFourTree22906
import Dec03.CloudFourTree22907
import Dec03.CloudFourTree22908
import Dec03.CloudFourTree22909
import Dec03.CloudFourTree22911
import Dec03.CloudFourTree22915
import Dec03.CloudFourTree22916
import Dec03.CloudFourTree22917
import Dec03.CloudFourTree22918
import Dec03.CloudFourTree22919
import Dec03.CloudFourTree22920
import Dec03.CloudFourTree22921
import Dec03.CloudFourTree22922
import Dec03.CloudFourTree22923
import Dec03.CloudFourTree22924
import Dec03.CloudFourTree22927
import Dec03.CloudFourTree22928
import Dec03.CloudFourTree22929
import Dec03.CloudFourTree22930
import Dec03.CloudFourTree22931
import Dec03.CloudFourTree22932
import Dec03.CloudFourTree22933
import Dec03.CloudFourTree22934
import Dec03.CloudFourTree22935
import Dec03.CloudFourTree22936
import Dec03.CloudFourTree22950
import Dec03.CloudFourTree22951
import Dec03.CloudFourTree22952
import Dec03.CloudFourTree22956
import Dec03.CloudFourTree22962
import Dec03.CloudFourTree22963
import Dec03.CloudFourTree22964
import Dec03.CloudFourTree22965
import Dec03.CloudFourTree22966
import Dec03.CloudFourTree22967
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0069
def cuts : List Cut := CloudFourTree18887.cuts ++ CloudFourTree35290.cuts ++ CloudFourTree32118.cuts ++ CloudFourTree30480.cuts ++ CloudFourTree22886.cuts ++ CloudFourTree22887.cuts ++ CloudFourTree22888.cuts ++ CloudFourTree22894.cuts ++ CloudFourTree22896.cuts ++ CloudFourTree22897.cuts ++ CloudFourTree22898.cuts ++ CloudFourTree22899.cuts ++ CloudFourTree22904.cuts ++ CloudFourTree22906.cuts ++ CloudFourTree22907.cuts ++ CloudFourTree22908.cuts ++ CloudFourTree22909.cuts ++ CloudFourTree22911.cuts ++ CloudFourTree22915.cuts ++ CloudFourTree22916.cuts ++ CloudFourTree22917.cuts ++ CloudFourTree22918.cuts ++ CloudFourTree22919.cuts ++ CloudFourTree22920.cuts ++ CloudFourTree22921.cuts ++ CloudFourTree22922.cuts ++ CloudFourTree22923.cuts ++ CloudFourTree22924.cuts ++ CloudFourTree22927.cuts ++ CloudFourTree22928.cuts ++ CloudFourTree22929.cuts ++ CloudFourTree22930.cuts ++ CloudFourTree22931.cuts ++ CloudFourTree22932.cuts ++ CloudFourTree22933.cuts ++ CloudFourTree22934.cuts ++ CloudFourTree22935.cuts ++ CloudFourTree22936.cuts ++ CloudFourTree22950.cuts ++ CloudFourTree22951.cuts ++ CloudFourTree22952.cuts ++ CloudFourTree22956.cuts ++ CloudFourTree22962.cuts ++ CloudFourTree22963.cuts ++ CloudFourTree22964.cuts ++ CloudFourTree22965.cuts ++ CloudFourTree22966.cuts ++ CloudFourTree22967.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourTree18887.covers) CloudFourTree35290.covers) CloudFourTree32118.covers) CloudFourTree30480.covers) CloudFourTree22886.covers) CloudFourTree22887.covers) CloudFourTree22888.covers) CloudFourTree22894.covers) CloudFourTree22896.covers) CloudFourTree22897.covers) CloudFourTree22898.covers) CloudFourTree22899.covers) CloudFourTree22904.covers) CloudFourTree22906.covers) CloudFourTree22907.covers) CloudFourTree22908.covers) CloudFourTree22909.covers) CloudFourTree22911.covers) CloudFourTree22915.covers) CloudFourTree22916.covers) CloudFourTree22917.covers) CloudFourTree22918.covers) CloudFourTree22919.covers) CloudFourTree22920.covers) CloudFourTree22921.covers) CloudFourTree22922.covers) CloudFourTree22923.covers) CloudFourTree22924.covers) CloudFourTree22927.covers) CloudFourTree22928.covers) CloudFourTree22929.covers) CloudFourTree22930.covers) CloudFourTree22931.covers) CloudFourTree22932.covers) CloudFourTree22933.covers) CloudFourTree22934.covers) CloudFourTree22935.covers) CloudFourTree22936.covers) CloudFourTree22950.covers) CloudFourTree22951.covers) CloudFourTree22952.covers) CloudFourTree22956.covers) CloudFourTree22962.covers) CloudFourTree22963.covers) CloudFourTree22964.covers) CloudFourTree22965.covers) CloudFourTree22966.covers) CloudFourTree22967.covers
#print axioms covers
end FifthStrict.CloudFourRegistry0069
