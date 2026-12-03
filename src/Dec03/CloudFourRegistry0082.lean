import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree22706
import Dec03.CloudFourTree14653
import Dec03.CloudFourTree14654
import Dec03.CloudFourTree14655
import Dec03.CloudFourTree14848
import Dec03.CloudFourTree14226
import Dec03.CloudFourTree22053
import Dec03.CloudFourTree22082
import Dec03.CloudFourTree22083
import Dec03.CloudFourTree22084
import Dec03.CloudFourTree15003
import Dec03.CloudFourTree36697
import Dec03.CloudFourTree36700
import Dec03.CloudFourTree15021
import Dec03.CloudFourTree15022
import Dec03.CloudFourTree14735
import Dec03.CloudFourTree36386
import Dec03.CloudFourTree36472
import Dec03.CloudFourTree36473
import Dec03.CloudFourTree22847
import Dec03.CloudFourTree36932
import Dec03.CloudFourTree36935
import Dec03.CloudFourTree22742
import Dec03.CloudFourTree36940
import Dec03.CloudFourTree15158
import Dec03.CloudFourTree15159
import Dec03.CloudFourTree15160
import Dec03.CloudFourTree15161
import Dec03.CloudFourTree21922
import Dec03.CloudFourTree14920
import Dec03.CloudFourTree14921
import Dec03.CloudFourTree14922
import Dec03.CloudFourTree14923
import Dec03.CloudFourTree14924
import Dec03.CloudFourTree14925
import Dec03.CloudFourTree14926
import Dec03.CloudFourTree22740
import Dec03.CloudFourTree36947
import Dec03.CloudFourTree22850
import Dec03.CloudFourTree22852
import Dec03.CloudFourTree21980
import Dec03.CloudFourTree21981
import Dec03.CloudFourTree21982
import Dec03.CloudFourTree21984
import Dec03.CloudFourTree21985
import Dec03.CloudFourTree21987
import Dec03.CloudFourTree21988
import Dec03.CloudFourTree15165
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0082
def cuts : List Cut := CloudFourTree22706.cuts ++ CloudFourTree14653.cuts ++ CloudFourTree14654.cuts ++ CloudFourTree14655.cuts ++ CloudFourTree14848.cuts ++ CloudFourTree14226.cuts ++ CloudFourTree22053.cuts ++ CloudFourTree22082.cuts ++ CloudFourTree22083.cuts ++ CloudFourTree22084.cuts ++ CloudFourTree15003.cuts ++ CloudFourTree36697.cuts ++ CloudFourTree36700.cuts ++ CloudFourTree15021.cuts ++ CloudFourTree15022.cuts ++ CloudFourTree14735.cuts ++ CloudFourTree36386.cuts ++ CloudFourTree36472.cuts ++ CloudFourTree36473.cuts ++ CloudFourTree22847.cuts ++ CloudFourTree36932.cuts ++ CloudFourTree36935.cuts ++ CloudFourTree22742.cuts ++ CloudFourTree36940.cuts ++ CloudFourTree15158.cuts ++ CloudFourTree15159.cuts ++ CloudFourTree15160.cuts ++ CloudFourTree15161.cuts ++ CloudFourTree21922.cuts ++ CloudFourTree14920.cuts ++ CloudFourTree14921.cuts ++ CloudFourTree14922.cuts ++ CloudFourTree14923.cuts ++ CloudFourTree14924.cuts ++ CloudFourTree14925.cuts ++ CloudFourTree14926.cuts ++ CloudFourTree22740.cuts ++ CloudFourTree36947.cuts ++ CloudFourTree22850.cuts ++ CloudFourTree22852.cuts ++ CloudFourTree21980.cuts ++ CloudFourTree21981.cuts ++ CloudFourTree21982.cuts ++ CloudFourTree21984.cuts ++ CloudFourTree21985.cuts ++ CloudFourTree21987.cuts ++ CloudFourTree21988.cuts ++ CloudFourTree15165.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append CloudFourTree22706.covers (CloudFourRegistrySupport.append CloudFourTree14653.covers (CloudFourRegistrySupport.append CloudFourTree14654.covers (CloudFourRegistrySupport.append CloudFourTree14655.covers (CloudFourRegistrySupport.append CloudFourTree14848.covers (CloudFourRegistrySupport.append CloudFourTree14226.covers (CloudFourRegistrySupport.append CloudFourTree22053.covers (CloudFourRegistrySupport.append CloudFourTree22082.covers (CloudFourRegistrySupport.append CloudFourTree22083.covers (CloudFourRegistrySupport.append CloudFourTree22084.covers (CloudFourRegistrySupport.append CloudFourTree15003.covers (CloudFourRegistrySupport.append CloudFourTree36697.covers (CloudFourRegistrySupport.append CloudFourTree36700.covers (CloudFourRegistrySupport.append CloudFourTree15021.covers (CloudFourRegistrySupport.append CloudFourTree15022.covers (CloudFourRegistrySupport.append CloudFourTree14735.covers (CloudFourRegistrySupport.append CloudFourTree36386.covers (CloudFourRegistrySupport.append CloudFourTree36472.covers (CloudFourRegistrySupport.append CloudFourTree36473.covers (CloudFourRegistrySupport.append CloudFourTree22847.covers (CloudFourRegistrySupport.append CloudFourTree36932.covers (CloudFourRegistrySupport.append CloudFourTree36935.covers (CloudFourRegistrySupport.append CloudFourTree22742.covers (CloudFourRegistrySupport.append CloudFourTree36940.covers (CloudFourRegistrySupport.append CloudFourTree15158.covers (CloudFourRegistrySupport.append CloudFourTree15159.covers (CloudFourRegistrySupport.append CloudFourTree15160.covers (CloudFourRegistrySupport.append CloudFourTree15161.covers (CloudFourRegistrySupport.append CloudFourTree21922.covers (CloudFourRegistrySupport.append CloudFourTree14920.covers (CloudFourRegistrySupport.append CloudFourTree14921.covers (CloudFourRegistrySupport.append CloudFourTree14922.covers (CloudFourRegistrySupport.append CloudFourTree14923.covers (CloudFourRegistrySupport.append CloudFourTree14924.covers (CloudFourRegistrySupport.append CloudFourTree14925.covers (CloudFourRegistrySupport.append CloudFourTree14926.covers (CloudFourRegistrySupport.append CloudFourTree22740.covers (CloudFourRegistrySupport.append CloudFourTree36947.covers (CloudFourRegistrySupport.append CloudFourTree22850.covers (CloudFourRegistrySupport.append CloudFourTree22852.covers (CloudFourRegistrySupport.append CloudFourTree21980.covers (CloudFourRegistrySupport.append CloudFourTree21981.covers (CloudFourRegistrySupport.append CloudFourTree21982.covers (CloudFourRegistrySupport.append CloudFourTree21984.covers (CloudFourRegistrySupport.append CloudFourTree21985.covers (CloudFourRegistrySupport.append CloudFourTree21987.covers (CloudFourRegistrySupport.append CloudFourTree21988.covers (CloudFourTree15165.covers)))))))))))))))))))))))))))))))))))))))))))))))
#print axioms covers
end FifthStrict.CloudFourRegistry0082
