import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree22968
import Dec03.CloudFourTree22969
import Dec03.CloudFourTree22970
import Dec03.CloudFourTree22971
import Dec03.CloudFourTree22972
import Dec03.CloudFourTree22973
import Dec03.CloudFourTree22974
import Dec03.CloudFourTree22975
import Dec03.CloudFourTree22976
import Dec03.CloudFourTree22977
import Dec03.CloudFourTree22980
import Dec03.CloudFourTree22989
import Dec03.CloudFourTree22990
import Dec03.CloudFourTree22994
import Dec03.CloudFourTree23002
import Dec03.CloudFourTree23003
import Dec03.CloudFourTree23004
import Dec03.CloudFourTree23005
import Dec03.CloudFourTree23006
import Dec03.CloudFourTree23007
import Dec03.CloudFourTree23009
import Dec03.CloudFourTree23010
import Dec03.CloudFourTree23020
import Dec03.CloudFourTree23021
import Dec03.CloudFourTree23022
import Dec03.CloudFourTree23023
import Dec03.CloudFourTree23026
import Dec03.CloudFourTree23027
import Dec03.CloudFourTree23028
import Dec03.CloudFourTree23037
import Dec03.CloudFourTree23038
import Dec03.CloudFourTree23039
import Dec03.CloudFourTree23040
import Dec03.CloudFourTree23041
import Dec03.CloudFourTree23051
import Dec03.CloudFourTree23052
import Dec03.CloudFourTree37045
import Dec03.CloudFourTree23053
import Dec03.CloudFourTree23054
import Dec03.CloudFourTree23055
import Dec03.CloudFourTree23056
import Dec03.CloudFourTree23060
import Dec03.CloudFourTree23067
import Dec03.CloudFourTree23084
import Dec03.CloudFourTree23087
import Dec03.CloudFourTree37051
import Dec03.CloudFourTree23100
import Dec03.CloudFourTree23107
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0070
def cuts : List Cut := CloudFourTree22968.cuts ++ CloudFourTree22969.cuts ++ CloudFourTree22970.cuts ++ CloudFourTree22971.cuts ++ CloudFourTree22972.cuts ++ CloudFourTree22973.cuts ++ CloudFourTree22974.cuts ++ CloudFourTree22975.cuts ++ CloudFourTree22976.cuts ++ CloudFourTree22977.cuts ++ CloudFourTree22980.cuts ++ CloudFourTree22989.cuts ++ CloudFourTree22990.cuts ++ CloudFourTree22994.cuts ++ CloudFourTree23002.cuts ++ CloudFourTree23003.cuts ++ CloudFourTree23004.cuts ++ CloudFourTree23005.cuts ++ CloudFourTree23006.cuts ++ CloudFourTree23007.cuts ++ CloudFourTree23009.cuts ++ CloudFourTree23010.cuts ++ CloudFourTree23020.cuts ++ CloudFourTree23021.cuts ++ CloudFourTree23022.cuts ++ CloudFourTree23023.cuts ++ CloudFourTree23026.cuts ++ CloudFourTree23027.cuts ++ CloudFourTree23028.cuts ++ CloudFourTree23037.cuts ++ CloudFourTree23038.cuts ++ CloudFourTree23039.cuts ++ CloudFourTree23040.cuts ++ CloudFourTree23041.cuts ++ CloudFourTree23051.cuts ++ CloudFourTree23052.cuts ++ CloudFourTree37045.cuts ++ CloudFourTree23053.cuts ++ CloudFourTree23054.cuts ++ CloudFourTree23055.cuts ++ CloudFourTree23056.cuts ++ CloudFourTree23060.cuts ++ CloudFourTree23067.cuts ++ CloudFourTree23084.cuts ++ CloudFourTree23087.cuts ++ CloudFourTree37051.cuts ++ CloudFourTree23100.cuts ++ CloudFourTree23107.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append CloudFourTree22968.covers (CloudFourRegistrySupport.append CloudFourTree22969.covers (CloudFourRegistrySupport.append CloudFourTree22970.covers (CloudFourRegistrySupport.append CloudFourTree22971.covers (CloudFourRegistrySupport.append CloudFourTree22972.covers (CloudFourRegistrySupport.append CloudFourTree22973.covers (CloudFourRegistrySupport.append CloudFourTree22974.covers (CloudFourRegistrySupport.append CloudFourTree22975.covers (CloudFourRegistrySupport.append CloudFourTree22976.covers (CloudFourRegistrySupport.append CloudFourTree22977.covers (CloudFourRegistrySupport.append CloudFourTree22980.covers (CloudFourRegistrySupport.append CloudFourTree22989.covers (CloudFourRegistrySupport.append CloudFourTree22990.covers (CloudFourRegistrySupport.append CloudFourTree22994.covers (CloudFourRegistrySupport.append CloudFourTree23002.covers (CloudFourRegistrySupport.append CloudFourTree23003.covers (CloudFourRegistrySupport.append CloudFourTree23004.covers (CloudFourRegistrySupport.append CloudFourTree23005.covers (CloudFourRegistrySupport.append CloudFourTree23006.covers (CloudFourRegistrySupport.append CloudFourTree23007.covers (CloudFourRegistrySupport.append CloudFourTree23009.covers (CloudFourRegistrySupport.append CloudFourTree23010.covers (CloudFourRegistrySupport.append CloudFourTree23020.covers (CloudFourRegistrySupport.append CloudFourTree23021.covers (CloudFourRegistrySupport.append CloudFourTree23022.covers (CloudFourRegistrySupport.append CloudFourTree23023.covers (CloudFourRegistrySupport.append CloudFourTree23026.covers (CloudFourRegistrySupport.append CloudFourTree23027.covers (CloudFourRegistrySupport.append CloudFourTree23028.covers (CloudFourRegistrySupport.append CloudFourTree23037.covers (CloudFourRegistrySupport.append CloudFourTree23038.covers (CloudFourRegistrySupport.append CloudFourTree23039.covers (CloudFourRegistrySupport.append CloudFourTree23040.covers (CloudFourRegistrySupport.append CloudFourTree23041.covers (CloudFourRegistrySupport.append CloudFourTree23051.covers (CloudFourRegistrySupport.append CloudFourTree23052.covers (CloudFourRegistrySupport.append CloudFourTree37045.covers (CloudFourRegistrySupport.append CloudFourTree23053.covers (CloudFourRegistrySupport.append CloudFourTree23054.covers (CloudFourRegistrySupport.append CloudFourTree23055.covers (CloudFourRegistrySupport.append CloudFourTree23056.covers (CloudFourRegistrySupport.append CloudFourTree23060.covers (CloudFourRegistrySupport.append CloudFourTree23067.covers (CloudFourRegistrySupport.append CloudFourTree23084.covers (CloudFourRegistrySupport.append CloudFourTree23087.covers (CloudFourRegistrySupport.append CloudFourTree37051.covers (CloudFourRegistrySupport.append CloudFourTree23100.covers (CloudFourTree23107.covers)))))))))))))))))))))))))))))))))))))))))))))))
#print axioms covers
end FifthStrict.CloudFourRegistry0070
