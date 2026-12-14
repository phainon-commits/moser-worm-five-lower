import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree22798
import Dec03.CloudFourTree14173
import Dec03.CloudFourTree14174
import Dec03.CloudFourTree14177
import Dec03.CloudFourTree14178
import Dec03.CloudFourTree14179
import Dec03.CloudFourTree14180
import Dec03.CloudFourTree14181
import Dec03.CloudFourTree14183
import Dec03.CloudFourTree14935
import Dec03.CloudFourTree14936
import Dec03.CloudFourTree14937
import Dec03.CloudFourTree14938
import Dec03.CloudFourTree14939
import Dec03.CloudFourTree14941
import Dec03.CloudFourTree14955
import Dec03.CloudFourTree14956
import Dec03.CloudFourTree14959
import Dec03.CloudFourTree14960
import Dec03.CloudFourTree14961
import Dec03.CloudFourTree14962
import Dec03.CloudFourTree14963
import Dec03.CloudFourTree14964
import Dec03.CloudFourTree14965
import Dec03.CloudFourTree14970
import Dec03.CloudFourTree14971
import Dec03.CloudFourTree14972
import Dec03.CloudFourTree14975
import Dec03.CloudFourTree14976
import Dec03.CloudFourTree14977
import Dec03.CloudFourTree14978
import Dec03.CloudFourTree22118
import Dec03.CloudFourTree22120
import Dec03.CloudFourTree20015
import Dec03.CloudFourTree20016
import Dec03.CloudFourTree35711
import Dec03.CloudFourTree34311
import Dec03.CloudFourTree35688
import Dec03.CloudFourTree22113
import Dec03.CloudFourTree22114
import Dec03.CloudFourTree16427
import Dec03.CloudFourTree26293
import Dec03.CloudFourTree36647
import Dec03.CloudFourTree37075
import Dec03.CloudFourTree37076
import Dec03.CloudFourTree14917
import Dec03.CloudFourTree14918
import Dec03.CloudFourTree36535
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0051
def cuts : List Cut := CloudFourTree22798.cuts ++ CloudFourTree14173.cuts ++ CloudFourTree14174.cuts ++ CloudFourTree14177.cuts ++ CloudFourTree14178.cuts ++ CloudFourTree14179.cuts ++ CloudFourTree14180.cuts ++ CloudFourTree14181.cuts ++ CloudFourTree14183.cuts ++ CloudFourTree14935.cuts ++ CloudFourTree14936.cuts ++ CloudFourTree14937.cuts ++ CloudFourTree14938.cuts ++ CloudFourTree14939.cuts ++ CloudFourTree14941.cuts ++ CloudFourTree14955.cuts ++ CloudFourTree14956.cuts ++ CloudFourTree14959.cuts ++ CloudFourTree14960.cuts ++ CloudFourTree14961.cuts ++ CloudFourTree14962.cuts ++ CloudFourTree14963.cuts ++ CloudFourTree14964.cuts ++ CloudFourTree14965.cuts ++ CloudFourTree14970.cuts ++ CloudFourTree14971.cuts ++ CloudFourTree14972.cuts ++ CloudFourTree14975.cuts ++ CloudFourTree14976.cuts ++ CloudFourTree14977.cuts ++ CloudFourTree14978.cuts ++ CloudFourTree22118.cuts ++ CloudFourTree22120.cuts ++ CloudFourTree20015.cuts ++ CloudFourTree20016.cuts ++ CloudFourTree35711.cuts ++ CloudFourTree34311.cuts ++ CloudFourTree35688.cuts ++ CloudFourTree22113.cuts ++ CloudFourTree22114.cuts ++ CloudFourTree16427.cuts ++ CloudFourTree26293.cuts ++ CloudFourTree36647.cuts ++ CloudFourTree37075.cuts ++ CloudFourTree37076.cuts ++ CloudFourTree14917.cuts ++ CloudFourTree14918.cuts ++ CloudFourTree36535.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourTree22798.covers) CloudFourTree14173.covers) CloudFourTree14174.covers) CloudFourTree14177.covers) CloudFourTree14178.covers) CloudFourTree14179.covers) CloudFourTree14180.covers) CloudFourTree14181.covers) CloudFourTree14183.covers) CloudFourTree14935.covers) CloudFourTree14936.covers) CloudFourTree14937.covers) CloudFourTree14938.covers) CloudFourTree14939.covers) CloudFourTree14941.covers) CloudFourTree14955.covers) CloudFourTree14956.covers) CloudFourTree14959.covers) CloudFourTree14960.covers) CloudFourTree14961.covers) CloudFourTree14962.covers) CloudFourTree14963.covers) CloudFourTree14964.covers) CloudFourTree14965.covers) CloudFourTree14970.covers) CloudFourTree14971.covers) CloudFourTree14972.covers) CloudFourTree14975.covers) CloudFourTree14976.covers) CloudFourTree14977.covers) CloudFourTree14978.covers) CloudFourTree22118.covers) CloudFourTree22120.covers) CloudFourTree20015.covers) CloudFourTree20016.covers) CloudFourTree35711.covers) CloudFourTree34311.covers) CloudFourTree35688.covers) CloudFourTree22113.covers) CloudFourTree22114.covers) CloudFourTree16427.covers) CloudFourTree26293.covers) CloudFourTree36647.covers) CloudFourTree37075.covers) CloudFourTree37076.covers) CloudFourTree14917.covers) CloudFourTree14918.covers) CloudFourTree36535.covers
#print axioms covers
end FifthStrict.CloudFourRegistry0051
