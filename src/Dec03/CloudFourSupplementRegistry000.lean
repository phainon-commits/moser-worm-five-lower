import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree02724
import Dec03.CloudFourTree07111
import Dec03.CloudFourTree08354
import Dec03.CloudFourTree09916
import Dec03.CloudFourTree14142
import Dec03.CloudFourTree14342
import Dec03.CloudFourTree14374
import Dec03.CloudFourTree14846
import Dec03.CloudFourTree14861
import Dec03.CloudFourTree14862
import Dec03.CloudFourTree14914
import Dec03.CloudFourTree14915
import Dec03.CloudFourTree15172
import Dec03.CloudFourTree20025
import Dec03.CloudFourTree21388
import Dec03.CloudFourTree21891
import Dec03.CloudFourTree21900
import Dec03.CloudFourTree21965
import Dec03.CloudFourTree22741
import Dec03.CloudFourTree22802
import Dec03.CloudFourTree22804
import Dec03.CloudFourTree26205
import Dec03.CloudFourTree26705
import Dec03.CloudFourTree28969
import Dec03.CloudFourTree35347
import Dec03.CloudFourTree35348
import Dec03.CloudFourTree35374
import Dec03.CloudFourTree35471
import Dec03.CloudFourTree35500
import Dec03.CloudFourTree35534
import Dec03.CloudFourTree36440
import Dec03.CloudFourTree36456
import Dec03.CloudFourTree37218
import Dec03.CloudFourTree37220
import Dec03.CloudFourTree37221
import Dec03.CloudFourTree37223
import Dec03.CloudFourTree37224
import Dec03.CloudFourTree37226
import Dec03.CloudFourTree37227
import Dec03.CloudFourTree37228
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourSupplementRegistry000
def cuts : List Cut := CloudFourTree02724.cuts ++ CloudFourTree07111.cuts ++ CloudFourTree08354.cuts ++ CloudFourTree09916.cuts ++ CloudFourTree14142.cuts ++ CloudFourTree14342.cuts ++ CloudFourTree14374.cuts ++ CloudFourTree14846.cuts ++ CloudFourTree14861.cuts ++ CloudFourTree14862.cuts ++ CloudFourTree14914.cuts ++ CloudFourTree14915.cuts ++ CloudFourTree15172.cuts ++ CloudFourTree20025.cuts ++ CloudFourTree21388.cuts ++ CloudFourTree21891.cuts ++ CloudFourTree21900.cuts ++ CloudFourTree21965.cuts ++ CloudFourTree22741.cuts ++ CloudFourTree22802.cuts ++ CloudFourTree22804.cuts ++ CloudFourTree26205.cuts ++ CloudFourTree26705.cuts ++ CloudFourTree28969.cuts ++ CloudFourTree35347.cuts ++ CloudFourTree35348.cuts ++ CloudFourTree35374.cuts ++ CloudFourTree35471.cuts ++ CloudFourTree35500.cuts ++ CloudFourTree35534.cuts ++ CloudFourTree36440.cuts ++ CloudFourTree36456.cuts ++ CloudFourTree37218.cuts ++ CloudFourTree37220.cuts ++ CloudFourTree37221.cuts ++ CloudFourTree37223.cuts ++ CloudFourTree37224.cuts ++ CloudFourTree37226.cuts ++ CloudFourTree37227.cuts ++ CloudFourTree37228.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourTree02724.covers) CloudFourTree07111.covers) CloudFourTree08354.covers) CloudFourTree09916.covers) CloudFourTree14142.covers) CloudFourTree14342.covers) CloudFourTree14374.covers) CloudFourTree14846.covers) CloudFourTree14861.covers) CloudFourTree14862.covers) CloudFourTree14914.covers) CloudFourTree14915.covers) CloudFourTree15172.covers) CloudFourTree20025.covers) CloudFourTree21388.covers) CloudFourTree21891.covers) CloudFourTree21900.covers) CloudFourTree21965.covers) CloudFourTree22741.covers) CloudFourTree22802.covers) CloudFourTree22804.covers) CloudFourTree26205.covers) CloudFourTree26705.covers) CloudFourTree28969.covers) CloudFourTree35347.covers) CloudFourTree35348.covers) CloudFourTree35374.covers) CloudFourTree35471.covers) CloudFourTree35500.covers) CloudFourTree35534.covers) CloudFourTree36440.covers) CloudFourTree36456.covers) CloudFourTree37218.covers) CloudFourTree37220.covers) CloudFourTree37221.covers) CloudFourTree37223.covers) CloudFourTree37224.covers) CloudFourTree37226.covers) CloudFourTree37227.covers) CloudFourTree37228.covers
#print axioms covers
end FifthStrict.CloudFourSupplementRegistry000
