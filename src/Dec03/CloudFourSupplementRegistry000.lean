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
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append CloudFourTree02724.covers (CloudFourRegistrySupport.append CloudFourTree07111.covers (CloudFourRegistrySupport.append CloudFourTree08354.covers (CloudFourRegistrySupport.append CloudFourTree09916.covers (CloudFourRegistrySupport.append CloudFourTree14142.covers (CloudFourRegistrySupport.append CloudFourTree14342.covers (CloudFourRegistrySupport.append CloudFourTree14374.covers (CloudFourRegistrySupport.append CloudFourTree14846.covers (CloudFourRegistrySupport.append CloudFourTree14861.covers (CloudFourRegistrySupport.append CloudFourTree14862.covers (CloudFourRegistrySupport.append CloudFourTree14914.covers (CloudFourRegistrySupport.append CloudFourTree14915.covers (CloudFourRegistrySupport.append CloudFourTree15172.covers (CloudFourRegistrySupport.append CloudFourTree20025.covers (CloudFourRegistrySupport.append CloudFourTree21388.covers (CloudFourRegistrySupport.append CloudFourTree21891.covers (CloudFourRegistrySupport.append CloudFourTree21900.covers (CloudFourRegistrySupport.append CloudFourTree21965.covers (CloudFourRegistrySupport.append CloudFourTree22741.covers (CloudFourRegistrySupport.append CloudFourTree22802.covers (CloudFourRegistrySupport.append CloudFourTree22804.covers (CloudFourRegistrySupport.append CloudFourTree26205.covers (CloudFourRegistrySupport.append CloudFourTree26705.covers (CloudFourRegistrySupport.append CloudFourTree28969.covers (CloudFourRegistrySupport.append CloudFourTree35347.covers (CloudFourRegistrySupport.append CloudFourTree35348.covers (CloudFourRegistrySupport.append CloudFourTree35374.covers (CloudFourRegistrySupport.append CloudFourTree35471.covers (CloudFourRegistrySupport.append CloudFourTree35500.covers (CloudFourRegistrySupport.append CloudFourTree35534.covers (CloudFourRegistrySupport.append CloudFourTree36440.covers (CloudFourRegistrySupport.append CloudFourTree36456.covers (CloudFourRegistrySupport.append CloudFourTree37218.covers (CloudFourRegistrySupport.append CloudFourTree37220.covers (CloudFourRegistrySupport.append CloudFourTree37221.covers (CloudFourRegistrySupport.append CloudFourTree37223.covers (CloudFourRegistrySupport.append CloudFourTree37224.covers (CloudFourRegistrySupport.append CloudFourTree37226.covers (CloudFourRegistrySupport.append CloudFourTree37227.covers (CloudFourTree37228.covers)))))))))))))))))))))))))))))))))))))))
#print axioms covers
end FifthStrict.CloudFourSupplementRegistry000
