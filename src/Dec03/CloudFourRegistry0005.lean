import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourPrimaryFast0005
import Dec03.CloudFourPrimaryFloor0000
import Dec03.CloudFourPrimaryFloor0001
import Dec03.CloudFourPrimaryFloor0002
import Dec03.CloudFourPrimaryFloor0003
import Dec03.CloudFourPrimaryFloor0004
import Dec03.CloudFourPrimaryFloor0005
import Dec03.CloudFourPrimaryFloor0006
import Dec03.CloudFourPrimaryFloor0007
import Dec03.CloudFourPrimaryFloor0008
import Dec03.CloudFourPrimaryFloor0009
import Dec03.CloudFourPrimaryFloor0010
import Dec03.CloudFourPrimaryFloor0011
import Dec03.CloudFourPrimaryFloor0012
import Dec03.CloudFourPrimaryFloor0013
import Dec03.CloudFourPrimaryFloor0014
import Dec03.CloudFourPrimaryFloor0015
import Dec03.CloudFourPrimaryFloor0016
import Dec03.CloudFourPrimaryFloor0017
import Dec03.CloudFourPrimaryFloor0018
import Dec03.CloudFourPrimaryFloor0019
import Dec03.CloudFourPrimaryFloor0020
import Dec03.CloudFourPrimaryFloor0021
import Dec03.CloudFourPrimaryFloor0022
import Dec03.CloudFourPrimaryFloor0023
import Dec03.CloudFourPrimaryFloor0024
import Dec03.CloudFourPrimaryFloor0025
import Dec03.CloudFourPrimaryFloor0026
import Dec03.CloudFourPrimaryFloor0027
import Dec03.CloudFourPrimaryFloor0028
import Dec03.CloudFourPrimaryFloor0029
import Dec03.CloudFourPrimaryFloor0030
import Dec03.CloudFourPrimaryFloor0031
import Dec03.CloudFourPrimaryFloor0032
import Dec03.CloudFourPrimaryFloor0033
import Dec03.CloudFourPrimaryFloor0034
import Dec03.CloudFourPrimaryFloor0035
import Dec03.CloudFourPrimaryFloor0036
import Dec03.CloudFourPrimaryFloor0037
import Dec03.CloudFourPrimaryFloor0038
import Dec03.CloudFourPrimaryFloor0039
import Dec03.CloudFourPrimaryFloor0040
import Dec03.CloudFourPrimaryFloor0041
import Dec03.CloudFourPrimaryFloor0042
import Dec03.CloudFourPrimaryFloor0043
import Dec03.CloudFourPrimaryFloor0044
import Dec03.CloudFourPrimaryFloor0045
import Dec03.CloudFourPrimaryFloor0046
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0005
def cuts : List Cut := CloudFourPrimaryFast0005.cuts ++ CloudFourPrimaryFloor0000.cuts ++ CloudFourPrimaryFloor0001.cuts ++ CloudFourPrimaryFloor0002.cuts ++ CloudFourPrimaryFloor0003.cuts ++ CloudFourPrimaryFloor0004.cuts ++ CloudFourPrimaryFloor0005.cuts ++ CloudFourPrimaryFloor0006.cuts ++ CloudFourPrimaryFloor0007.cuts ++ CloudFourPrimaryFloor0008.cuts ++ CloudFourPrimaryFloor0009.cuts ++ CloudFourPrimaryFloor0010.cuts ++ CloudFourPrimaryFloor0011.cuts ++ CloudFourPrimaryFloor0012.cuts ++ CloudFourPrimaryFloor0013.cuts ++ CloudFourPrimaryFloor0014.cuts ++ CloudFourPrimaryFloor0015.cuts ++ CloudFourPrimaryFloor0016.cuts ++ CloudFourPrimaryFloor0017.cuts ++ CloudFourPrimaryFloor0018.cuts ++ CloudFourPrimaryFloor0019.cuts ++ CloudFourPrimaryFloor0020.cuts ++ CloudFourPrimaryFloor0021.cuts ++ CloudFourPrimaryFloor0022.cuts ++ CloudFourPrimaryFloor0023.cuts ++ CloudFourPrimaryFloor0024.cuts ++ CloudFourPrimaryFloor0025.cuts ++ CloudFourPrimaryFloor0026.cuts ++ CloudFourPrimaryFloor0027.cuts ++ CloudFourPrimaryFloor0028.cuts ++ CloudFourPrimaryFloor0029.cuts ++ CloudFourPrimaryFloor0030.cuts ++ CloudFourPrimaryFloor0031.cuts ++ CloudFourPrimaryFloor0032.cuts ++ CloudFourPrimaryFloor0033.cuts ++ CloudFourPrimaryFloor0034.cuts ++ CloudFourPrimaryFloor0035.cuts ++ CloudFourPrimaryFloor0036.cuts ++ CloudFourPrimaryFloor0037.cuts ++ CloudFourPrimaryFloor0038.cuts ++ CloudFourPrimaryFloor0039.cuts ++ CloudFourPrimaryFloor0040.cuts ++ CloudFourPrimaryFloor0041.cuts ++ CloudFourPrimaryFloor0042.cuts ++ CloudFourPrimaryFloor0043.cuts ++ CloudFourPrimaryFloor0044.cuts ++ CloudFourPrimaryFloor0045.cuts ++ CloudFourPrimaryFloor0046.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourPrimaryFast0005.covers) CloudFourPrimaryFloor0000.covers) CloudFourPrimaryFloor0001.covers) CloudFourPrimaryFloor0002.covers) CloudFourPrimaryFloor0003.covers) CloudFourPrimaryFloor0004.covers) CloudFourPrimaryFloor0005.covers) CloudFourPrimaryFloor0006.covers) CloudFourPrimaryFloor0007.covers) CloudFourPrimaryFloor0008.covers) CloudFourPrimaryFloor0009.covers) CloudFourPrimaryFloor0010.covers) CloudFourPrimaryFloor0011.covers) CloudFourPrimaryFloor0012.covers) CloudFourPrimaryFloor0013.covers) CloudFourPrimaryFloor0014.covers) CloudFourPrimaryFloor0015.covers) CloudFourPrimaryFloor0016.covers) CloudFourPrimaryFloor0017.covers) CloudFourPrimaryFloor0018.covers) CloudFourPrimaryFloor0019.covers) CloudFourPrimaryFloor0020.covers) CloudFourPrimaryFloor0021.covers) CloudFourPrimaryFloor0022.covers) CloudFourPrimaryFloor0023.covers) CloudFourPrimaryFloor0024.covers) CloudFourPrimaryFloor0025.covers) CloudFourPrimaryFloor0026.covers) CloudFourPrimaryFloor0027.covers) CloudFourPrimaryFloor0028.covers) CloudFourPrimaryFloor0029.covers) CloudFourPrimaryFloor0030.covers) CloudFourPrimaryFloor0031.covers) CloudFourPrimaryFloor0032.covers) CloudFourPrimaryFloor0033.covers) CloudFourPrimaryFloor0034.covers) CloudFourPrimaryFloor0035.covers) CloudFourPrimaryFloor0036.covers) CloudFourPrimaryFloor0037.covers) CloudFourPrimaryFloor0038.covers) CloudFourPrimaryFloor0039.covers) CloudFourPrimaryFloor0040.covers) CloudFourPrimaryFloor0041.covers) CloudFourPrimaryFloor0042.covers) CloudFourPrimaryFloor0043.covers) CloudFourPrimaryFloor0044.covers) CloudFourPrimaryFloor0045.covers) CloudFourPrimaryFloor0046.covers
#print axioms covers
end FifthStrict.CloudFourRegistry0005
