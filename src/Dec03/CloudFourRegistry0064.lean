import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree22045
import Dec03.CloudFourTree22064
import Dec03.CloudFourTree22073
import Dec03.CloudFourTree22074
import Dec03.CloudFourTree22774
import Dec03.CloudFourTree22775
import Dec03.CloudFourTree22776
import Dec03.CloudFourTree22777
import Dec03.CloudFourTree22778
import Dec03.CloudFourTree22779
import Dec03.CloudFourTree22780
import Dec03.CloudFourTree22781
import Dec03.CloudFourTree22782
import Dec03.CloudFourTree22783
import Dec03.CloudFourTree22784
import Dec03.CloudFourTree22785
import Dec03.CloudFourTree22786
import Dec03.CloudFourTree22787
import Dec03.CloudFourTree22788
import Dec03.CloudFourTree23332
import Dec03.CloudFourTree23341
import Dec03.CloudFourTree14988
import Dec03.CloudFourTree14989
import Dec03.CloudFourTree14991
import Dec03.CloudFourTree14992
import Dec03.CloudFourTree14993
import Dec03.CloudFourTree14999
import Dec03.CloudFourTree15001
import Dec03.CloudFourTree15020
import Dec03.CloudFourTree23722
import Dec03.CloudFourTree23725
import Dec03.CloudFourTree36658
import Dec03.CloudFourTree36661
import Dec03.CloudFourTree36662
import Dec03.CloudFourTree36663
import Dec03.CloudFourTree36685
import Dec03.CloudFourTree36695
import Dec03.CloudFourTree17518
import Dec03.CloudFourTree23248
import Dec03.CloudFourTree36934
import Dec03.CloudFourTree33214
import Dec03.CloudFourTree16652
import Dec03.CloudFourTree31461
import Dec03.CloudFourTree31440
import Dec03.CloudFourTree33237
import Dec03.CloudFourTree21790
import Dec03.CloudFourTree18585
import Dec03.CloudFourTree18586
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0064
def cuts : List Cut := CloudFourTree22045.cuts ++ CloudFourTree22064.cuts ++ CloudFourTree22073.cuts ++ CloudFourTree22074.cuts ++ CloudFourTree22774.cuts ++ CloudFourTree22775.cuts ++ CloudFourTree22776.cuts ++ CloudFourTree22777.cuts ++ CloudFourTree22778.cuts ++ CloudFourTree22779.cuts ++ CloudFourTree22780.cuts ++ CloudFourTree22781.cuts ++ CloudFourTree22782.cuts ++ CloudFourTree22783.cuts ++ CloudFourTree22784.cuts ++ CloudFourTree22785.cuts ++ CloudFourTree22786.cuts ++ CloudFourTree22787.cuts ++ CloudFourTree22788.cuts ++ CloudFourTree23332.cuts ++ CloudFourTree23341.cuts ++ CloudFourTree14988.cuts ++ CloudFourTree14989.cuts ++ CloudFourTree14991.cuts ++ CloudFourTree14992.cuts ++ CloudFourTree14993.cuts ++ CloudFourTree14999.cuts ++ CloudFourTree15001.cuts ++ CloudFourTree15020.cuts ++ CloudFourTree23722.cuts ++ CloudFourTree23725.cuts ++ CloudFourTree36658.cuts ++ CloudFourTree36661.cuts ++ CloudFourTree36662.cuts ++ CloudFourTree36663.cuts ++ CloudFourTree36685.cuts ++ CloudFourTree36695.cuts ++ CloudFourTree17518.cuts ++ CloudFourTree23248.cuts ++ CloudFourTree36934.cuts ++ CloudFourTree33214.cuts ++ CloudFourTree16652.cuts ++ CloudFourTree31461.cuts ++ CloudFourTree31440.cuts ++ CloudFourTree33237.cuts ++ CloudFourTree21790.cuts ++ CloudFourTree18585.cuts ++ CloudFourTree18586.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourTree22045.covers) CloudFourTree22064.covers) CloudFourTree22073.covers) CloudFourTree22074.covers) CloudFourTree22774.covers) CloudFourTree22775.covers) CloudFourTree22776.covers) CloudFourTree22777.covers) CloudFourTree22778.covers) CloudFourTree22779.covers) CloudFourTree22780.covers) CloudFourTree22781.covers) CloudFourTree22782.covers) CloudFourTree22783.covers) CloudFourTree22784.covers) CloudFourTree22785.covers) CloudFourTree22786.covers) CloudFourTree22787.covers) CloudFourTree22788.covers) CloudFourTree23332.covers) CloudFourTree23341.covers) CloudFourTree14988.covers) CloudFourTree14989.covers) CloudFourTree14991.covers) CloudFourTree14992.covers) CloudFourTree14993.covers) CloudFourTree14999.covers) CloudFourTree15001.covers) CloudFourTree15020.covers) CloudFourTree23722.covers) CloudFourTree23725.covers) CloudFourTree36658.covers) CloudFourTree36661.covers) CloudFourTree36662.covers) CloudFourTree36663.covers) CloudFourTree36685.covers) CloudFourTree36695.covers) CloudFourTree17518.covers) CloudFourTree23248.covers) CloudFourTree36934.covers) CloudFourTree33214.covers) CloudFourTree16652.covers) CloudFourTree31461.covers) CloudFourTree31440.covers) CloudFourTree33237.covers) CloudFourTree21790.covers) CloudFourTree18585.covers) CloudFourTree18586.covers
#print axioms covers
end FifthStrict.CloudFourRegistry0064
