import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree14631
import Dec03.CloudFourTree14641
import Dec03.CloudFourTree14811
import Dec03.CloudFourTree14812
import Dec03.CloudFourTree14813
import Dec03.CloudFourTree14814
import Dec03.CloudFourTree14816
import Dec03.CloudFourTree14827
import Dec03.CloudFourTree14828
import Dec03.CloudFourTree14830
import Dec03.CloudFourTree14831
import Dec03.CloudFourTree14832
import Dec03.CloudFourTree14833
import Dec03.CloudFourTree14834
import Dec03.CloudFourTree14847
import Dec03.CloudFourTree22493
import Dec03.CloudFourTree22703
import Dec03.CloudFourTree14200
import Dec03.CloudFourTree14201
import Dec03.CloudFourTree14203
import Dec03.CloudFourTree14204
import Dec03.CloudFourTree14208
import Dec03.CloudFourTree14209
import Dec03.CloudFourTree14211
import Dec03.CloudFourTree14212
import Dec03.CloudFourTree14213
import Dec03.CloudFourTree14221
import Dec03.CloudFourTree14222
import Dec03.CloudFourTree14224
import Dec03.CloudFourTree14225
import Dec03.CloudFourTree14227
import Dec03.CloudFourTree14980
import Dec03.CloudFourTree14981
import Dec03.CloudFourTree14982
import Dec03.CloudFourTree14983
import Dec03.CloudFourTree14984
import Dec03.CloudFourTree14985
import Dec03.CloudFourTree14986
import Dec03.CloudFourTree22013
import Dec03.CloudFourTree22014
import Dec03.CloudFourTree22015
import Dec03.CloudFourTree22016
import Dec03.CloudFourTree22017
import Dec03.CloudFourTree22024
import Dec03.CloudFourTree22026
import Dec03.CloudFourTree22027
import Dec03.CloudFourTree22043
import Dec03.CloudFourTree22044
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0063
def cuts : List Cut := CloudFourTree14631.cuts ++ CloudFourTree14641.cuts ++ CloudFourTree14811.cuts ++ CloudFourTree14812.cuts ++ CloudFourTree14813.cuts ++ CloudFourTree14814.cuts ++ CloudFourTree14816.cuts ++ CloudFourTree14827.cuts ++ CloudFourTree14828.cuts ++ CloudFourTree14830.cuts ++ CloudFourTree14831.cuts ++ CloudFourTree14832.cuts ++ CloudFourTree14833.cuts ++ CloudFourTree14834.cuts ++ CloudFourTree14847.cuts ++ CloudFourTree22493.cuts ++ CloudFourTree22703.cuts ++ CloudFourTree14200.cuts ++ CloudFourTree14201.cuts ++ CloudFourTree14203.cuts ++ CloudFourTree14204.cuts ++ CloudFourTree14208.cuts ++ CloudFourTree14209.cuts ++ CloudFourTree14211.cuts ++ CloudFourTree14212.cuts ++ CloudFourTree14213.cuts ++ CloudFourTree14221.cuts ++ CloudFourTree14222.cuts ++ CloudFourTree14224.cuts ++ CloudFourTree14225.cuts ++ CloudFourTree14227.cuts ++ CloudFourTree14980.cuts ++ CloudFourTree14981.cuts ++ CloudFourTree14982.cuts ++ CloudFourTree14983.cuts ++ CloudFourTree14984.cuts ++ CloudFourTree14985.cuts ++ CloudFourTree14986.cuts ++ CloudFourTree22013.cuts ++ CloudFourTree22014.cuts ++ CloudFourTree22015.cuts ++ CloudFourTree22016.cuts ++ CloudFourTree22017.cuts ++ CloudFourTree22024.cuts ++ CloudFourTree22026.cuts ++ CloudFourTree22027.cuts ++ CloudFourTree22043.cuts ++ CloudFourTree22044.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append CloudFourTree14631.covers (CloudFourRegistrySupport.append CloudFourTree14641.covers (CloudFourRegistrySupport.append CloudFourTree14811.covers (CloudFourRegistrySupport.append CloudFourTree14812.covers (CloudFourRegistrySupport.append CloudFourTree14813.covers (CloudFourRegistrySupport.append CloudFourTree14814.covers (CloudFourRegistrySupport.append CloudFourTree14816.covers (CloudFourRegistrySupport.append CloudFourTree14827.covers (CloudFourRegistrySupport.append CloudFourTree14828.covers (CloudFourRegistrySupport.append CloudFourTree14830.covers (CloudFourRegistrySupport.append CloudFourTree14831.covers (CloudFourRegistrySupport.append CloudFourTree14832.covers (CloudFourRegistrySupport.append CloudFourTree14833.covers (CloudFourRegistrySupport.append CloudFourTree14834.covers (CloudFourRegistrySupport.append CloudFourTree14847.covers (CloudFourRegistrySupport.append CloudFourTree22493.covers (CloudFourRegistrySupport.append CloudFourTree22703.covers (CloudFourRegistrySupport.append CloudFourTree14200.covers (CloudFourRegistrySupport.append CloudFourTree14201.covers (CloudFourRegistrySupport.append CloudFourTree14203.covers (CloudFourRegistrySupport.append CloudFourTree14204.covers (CloudFourRegistrySupport.append CloudFourTree14208.covers (CloudFourRegistrySupport.append CloudFourTree14209.covers (CloudFourRegistrySupport.append CloudFourTree14211.covers (CloudFourRegistrySupport.append CloudFourTree14212.covers (CloudFourRegistrySupport.append CloudFourTree14213.covers (CloudFourRegistrySupport.append CloudFourTree14221.covers (CloudFourRegistrySupport.append CloudFourTree14222.covers (CloudFourRegistrySupport.append CloudFourTree14224.covers (CloudFourRegistrySupport.append CloudFourTree14225.covers (CloudFourRegistrySupport.append CloudFourTree14227.covers (CloudFourRegistrySupport.append CloudFourTree14980.covers (CloudFourRegistrySupport.append CloudFourTree14981.covers (CloudFourRegistrySupport.append CloudFourTree14982.covers (CloudFourRegistrySupport.append CloudFourTree14983.covers (CloudFourRegistrySupport.append CloudFourTree14984.covers (CloudFourRegistrySupport.append CloudFourTree14985.covers (CloudFourRegistrySupport.append CloudFourTree14986.covers (CloudFourRegistrySupport.append CloudFourTree22013.covers (CloudFourRegistrySupport.append CloudFourTree22014.covers (CloudFourRegistrySupport.append CloudFourTree22015.covers (CloudFourRegistrySupport.append CloudFourTree22016.covers (CloudFourRegistrySupport.append CloudFourTree22017.covers (CloudFourRegistrySupport.append CloudFourTree22024.covers (CloudFourRegistrySupport.append CloudFourTree22026.covers (CloudFourRegistrySupport.append CloudFourTree22027.covers (CloudFourRegistrySupport.append CloudFourTree22043.covers (CloudFourTree22044.covers)))))))))))))))))))))))))))))))))))))))))))))))
#print axioms covers
end FifthStrict.CloudFourRegistry0063
