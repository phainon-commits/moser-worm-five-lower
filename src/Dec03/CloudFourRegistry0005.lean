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
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append CloudFourPrimaryFast0005.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0000.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0001.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0002.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0003.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0004.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0005.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0006.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0007.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0008.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0009.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0010.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0011.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0012.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0013.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0014.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0015.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0016.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0017.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0018.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0019.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0020.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0021.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0022.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0023.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0024.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0025.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0026.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0027.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0028.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0029.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0030.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0031.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0032.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0033.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0034.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0035.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0036.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0037.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0038.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0039.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0040.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0041.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0042.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0043.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0044.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0045.covers (CloudFourPrimaryFloor0046.covers)))))))))))))))))))))))))))))))))))))))))))))))
#print axioms covers
end FifthStrict.CloudFourRegistry0005
