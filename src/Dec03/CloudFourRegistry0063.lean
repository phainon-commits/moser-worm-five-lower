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
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourTree14631.covers) CloudFourTree14641.covers) CloudFourTree14811.covers) CloudFourTree14812.covers) CloudFourTree14813.covers) CloudFourTree14814.covers) CloudFourTree14816.covers) CloudFourTree14827.covers) CloudFourTree14828.covers) CloudFourTree14830.covers) CloudFourTree14831.covers) CloudFourTree14832.covers) CloudFourTree14833.covers) CloudFourTree14834.covers) CloudFourTree14847.covers) CloudFourTree22493.covers) CloudFourTree22703.covers) CloudFourTree14200.covers) CloudFourTree14201.covers) CloudFourTree14203.covers) CloudFourTree14204.covers) CloudFourTree14208.covers) CloudFourTree14209.covers) CloudFourTree14211.covers) CloudFourTree14212.covers) CloudFourTree14213.covers) CloudFourTree14221.covers) CloudFourTree14222.covers) CloudFourTree14224.covers) CloudFourTree14225.covers) CloudFourTree14227.covers) CloudFourTree14980.covers) CloudFourTree14981.covers) CloudFourTree14982.covers) CloudFourTree14983.covers) CloudFourTree14984.covers) CloudFourTree14985.covers) CloudFourTree14986.covers) CloudFourTree22013.covers) CloudFourTree22014.covers) CloudFourTree22015.covers) CloudFourTree22016.covers) CloudFourTree22017.covers) CloudFourTree22024.covers) CloudFourTree22026.covers) CloudFourTree22027.covers) CloudFourTree22043.covers) CloudFourTree22044.covers
#print axioms covers
end FifthStrict.CloudFourRegistry0063
