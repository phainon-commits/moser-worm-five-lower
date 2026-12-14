import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree29915
import Dec03.CloudFourTree20564
import Dec03.CloudFourTree17560
import Dec03.CloudFourTree21821
import Dec03.CloudFourTree13428
import Dec03.CloudFourTree12705
import Dec03.CloudFourTree12708
import Dec03.CloudFourTree19556
import Dec03.CloudFourTree09736
import Dec03.CloudFourTree09745
import Dec03.CloudFourTree19588
import Dec03.CloudFourTree18645
import Dec03.CloudFourTree11451
import Dec03.CloudFourTree18640
import Dec03.CloudFourTree17612
import Dec03.CloudFourTree02701
import Dec03.CloudFourTree19566
import Dec03.CloudFourTree27067
import Dec03.CloudFourTree21845
import Dec03.CloudFourTree02706
import Dec03.CloudFourTree08398
import Dec03.CloudFourTree06113
import Dec03.CloudFourTree04622
import Dec03.CloudFourTree02722
import Dec03.CloudFourTree25776
import Dec03.CloudFourTree19602
import Dec03.CloudFourTree16045
import Dec03.CloudFourTree08407
import Dec03.CloudFourTree22853
import Dec03.CloudFourTree15179
import Dec03.CloudFourTree15180
import Dec03.CloudFourTree16085
import Dec03.CloudFourTree07396
import Dec03.CloudFourTree11474
import Dec03.CloudFourTree18659
import Dec03.CloudFourTree12883
import Dec03.CloudFourTree12220
import Dec03.CloudFourTree12866
import Dec03.CloudFourTree20649
import Dec03.CloudFourTree02758
import Dec03.CloudFourTree09388
import Dec03.CloudFourTree08915
import Dec03.CloudFourTree08939
import Dec03.CloudFourTree19663
import Dec03.CloudFourTree17732
import Dec03.CloudFourTree02780
import Dec03.CloudFourTree15395
import Dec03.CloudFourTree24266
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0066
def cuts : List Cut := CloudFourTree29915.cuts ++ CloudFourTree20564.cuts ++ CloudFourTree17560.cuts ++ CloudFourTree21821.cuts ++ CloudFourTree13428.cuts ++ CloudFourTree12705.cuts ++ CloudFourTree12708.cuts ++ CloudFourTree19556.cuts ++ CloudFourTree09736.cuts ++ CloudFourTree09745.cuts ++ CloudFourTree19588.cuts ++ CloudFourTree18645.cuts ++ CloudFourTree11451.cuts ++ CloudFourTree18640.cuts ++ CloudFourTree17612.cuts ++ CloudFourTree02701.cuts ++ CloudFourTree19566.cuts ++ CloudFourTree27067.cuts ++ CloudFourTree21845.cuts ++ CloudFourTree02706.cuts ++ CloudFourTree08398.cuts ++ CloudFourTree06113.cuts ++ CloudFourTree04622.cuts ++ CloudFourTree02722.cuts ++ CloudFourTree25776.cuts ++ CloudFourTree19602.cuts ++ CloudFourTree16045.cuts ++ CloudFourTree08407.cuts ++ CloudFourTree22853.cuts ++ CloudFourTree15179.cuts ++ CloudFourTree15180.cuts ++ CloudFourTree16085.cuts ++ CloudFourTree07396.cuts ++ CloudFourTree11474.cuts ++ CloudFourTree18659.cuts ++ CloudFourTree12883.cuts ++ CloudFourTree12220.cuts ++ CloudFourTree12866.cuts ++ CloudFourTree20649.cuts ++ CloudFourTree02758.cuts ++ CloudFourTree09388.cuts ++ CloudFourTree08915.cuts ++ CloudFourTree08939.cuts ++ CloudFourTree19663.cuts ++ CloudFourTree17732.cuts ++ CloudFourTree02780.cuts ++ CloudFourTree15395.cuts ++ CloudFourTree24266.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourTree29915.covers) CloudFourTree20564.covers) CloudFourTree17560.covers) CloudFourTree21821.covers) CloudFourTree13428.covers) CloudFourTree12705.covers) CloudFourTree12708.covers) CloudFourTree19556.covers) CloudFourTree09736.covers) CloudFourTree09745.covers) CloudFourTree19588.covers) CloudFourTree18645.covers) CloudFourTree11451.covers) CloudFourTree18640.covers) CloudFourTree17612.covers) CloudFourTree02701.covers) CloudFourTree19566.covers) CloudFourTree27067.covers) CloudFourTree21845.covers) CloudFourTree02706.covers) CloudFourTree08398.covers) CloudFourTree06113.covers) CloudFourTree04622.covers) CloudFourTree02722.covers) CloudFourTree25776.covers) CloudFourTree19602.covers) CloudFourTree16045.covers) CloudFourTree08407.covers) CloudFourTree22853.covers) CloudFourTree15179.covers) CloudFourTree15180.covers) CloudFourTree16085.covers) CloudFourTree07396.covers) CloudFourTree11474.covers) CloudFourTree18659.covers) CloudFourTree12883.covers) CloudFourTree12220.covers) CloudFourTree12866.covers) CloudFourTree20649.covers) CloudFourTree02758.covers) CloudFourTree09388.covers) CloudFourTree08915.covers) CloudFourTree08939.covers) CloudFourTree19663.covers) CloudFourTree17732.covers) CloudFourTree02780.covers) CloudFourTree15395.covers) CloudFourTree24266.covers
#print axioms covers
end FifthStrict.CloudFourRegistry0066
