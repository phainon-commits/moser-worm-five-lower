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
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append CloudFourTree22045.covers (CloudFourRegistrySupport.append CloudFourTree22064.covers (CloudFourRegistrySupport.append CloudFourTree22073.covers (CloudFourRegistrySupport.append CloudFourTree22074.covers (CloudFourRegistrySupport.append CloudFourTree22774.covers (CloudFourRegistrySupport.append CloudFourTree22775.covers (CloudFourRegistrySupport.append CloudFourTree22776.covers (CloudFourRegistrySupport.append CloudFourTree22777.covers (CloudFourRegistrySupport.append CloudFourTree22778.covers (CloudFourRegistrySupport.append CloudFourTree22779.covers (CloudFourRegistrySupport.append CloudFourTree22780.covers (CloudFourRegistrySupport.append CloudFourTree22781.covers (CloudFourRegistrySupport.append CloudFourTree22782.covers (CloudFourRegistrySupport.append CloudFourTree22783.covers (CloudFourRegistrySupport.append CloudFourTree22784.covers (CloudFourRegistrySupport.append CloudFourTree22785.covers (CloudFourRegistrySupport.append CloudFourTree22786.covers (CloudFourRegistrySupport.append CloudFourTree22787.covers (CloudFourRegistrySupport.append CloudFourTree22788.covers (CloudFourRegistrySupport.append CloudFourTree23332.covers (CloudFourRegistrySupport.append CloudFourTree23341.covers (CloudFourRegistrySupport.append CloudFourTree14988.covers (CloudFourRegistrySupport.append CloudFourTree14989.covers (CloudFourRegistrySupport.append CloudFourTree14991.covers (CloudFourRegistrySupport.append CloudFourTree14992.covers (CloudFourRegistrySupport.append CloudFourTree14993.covers (CloudFourRegistrySupport.append CloudFourTree14999.covers (CloudFourRegistrySupport.append CloudFourTree15001.covers (CloudFourRegistrySupport.append CloudFourTree15020.covers (CloudFourRegistrySupport.append CloudFourTree23722.covers (CloudFourRegistrySupport.append CloudFourTree23725.covers (CloudFourRegistrySupport.append CloudFourTree36658.covers (CloudFourRegistrySupport.append CloudFourTree36661.covers (CloudFourRegistrySupport.append CloudFourTree36662.covers (CloudFourRegistrySupport.append CloudFourTree36663.covers (CloudFourRegistrySupport.append CloudFourTree36685.covers (CloudFourRegistrySupport.append CloudFourTree36695.covers (CloudFourRegistrySupport.append CloudFourTree17518.covers (CloudFourRegistrySupport.append CloudFourTree23248.covers (CloudFourRegistrySupport.append CloudFourTree36934.covers (CloudFourRegistrySupport.append CloudFourTree33214.covers (CloudFourRegistrySupport.append CloudFourTree16652.covers (CloudFourRegistrySupport.append CloudFourTree31461.covers (CloudFourRegistrySupport.append CloudFourTree31440.covers (CloudFourRegistrySupport.append CloudFourTree33237.covers (CloudFourRegistrySupport.append CloudFourTree21790.covers (CloudFourRegistrySupport.append CloudFourTree18585.covers (CloudFourTree18586.covers)))))))))))))))))))))))))))))))))))))))))))))))
#print axioms covers
end FifthStrict.CloudFourRegistry0064
