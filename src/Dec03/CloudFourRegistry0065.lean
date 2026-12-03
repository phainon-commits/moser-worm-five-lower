import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree36933
import Dec03.CloudFourTree22925
import Dec03.CloudFourTree14117
import Dec03.CloudFourTree11414
import Dec03.CloudFourTree36941
import Dec03.CloudFourTree17582
import Dec03.CloudFourTree36564
import Dec03.CloudFourTree23217
import Dec03.CloudFourTree23218
import Dec03.CloudFourTree19490
import Dec03.CloudFourTree19492
import Dec03.CloudFourTree19493
import Dec03.CloudFourTree19495
import Dec03.CloudFourTree28283
import Dec03.CloudFourTree18606
import Dec03.CloudFourTree18609
import Dec03.CloudFourTree17548
import Dec03.CloudFourTree28291
import Dec03.CloudFourTree17550
import Dec03.CloudFourTree28300
import Dec03.CloudFourTree21765
import Dec03.CloudFourTree21766
import Dec03.CloudFourTree19501
import Dec03.CloudFourTree17551
import Dec03.CloudFourTree33322
import Dec03.CloudFourTree33323
import Dec03.CloudFourTree31484
import Dec03.CloudFourTree31477
import Dec03.CloudFourTree18601
import Dec03.CloudFourTree22851
import Dec03.CloudFourTree21986
import Dec03.CloudFourTree29880
import Dec03.CloudFourTree10850
import Dec03.CloudFourTree36986
import Dec03.CloudFourTree28358
import Dec03.CloudFourTree20583
import Dec03.CloudFourTree34909
import Dec03.CloudFourTree31535
import Dec03.CloudFourTree34932
import Dec03.CloudFourTree18614
import Dec03.CloudFourTree15947
import Dec03.CloudFourTree19500
import Dec03.CloudFourTree12166
import Dec03.CloudFourTree17574
import Dec03.CloudFourTree17578
import Dec03.CloudFourTree12157
import Dec03.CloudFourTree12160
import Dec03.CloudFourTree28341
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0065
def cuts : List Cut := CloudFourTree36933.cuts ++ CloudFourTree22925.cuts ++ CloudFourTree14117.cuts ++ CloudFourTree11414.cuts ++ CloudFourTree36941.cuts ++ CloudFourTree17582.cuts ++ CloudFourTree36564.cuts ++ CloudFourTree23217.cuts ++ CloudFourTree23218.cuts ++ CloudFourTree19490.cuts ++ CloudFourTree19492.cuts ++ CloudFourTree19493.cuts ++ CloudFourTree19495.cuts ++ CloudFourTree28283.cuts ++ CloudFourTree18606.cuts ++ CloudFourTree18609.cuts ++ CloudFourTree17548.cuts ++ CloudFourTree28291.cuts ++ CloudFourTree17550.cuts ++ CloudFourTree28300.cuts ++ CloudFourTree21765.cuts ++ CloudFourTree21766.cuts ++ CloudFourTree19501.cuts ++ CloudFourTree17551.cuts ++ CloudFourTree33322.cuts ++ CloudFourTree33323.cuts ++ CloudFourTree31484.cuts ++ CloudFourTree31477.cuts ++ CloudFourTree18601.cuts ++ CloudFourTree22851.cuts ++ CloudFourTree21986.cuts ++ CloudFourTree29880.cuts ++ CloudFourTree10850.cuts ++ CloudFourTree36986.cuts ++ CloudFourTree28358.cuts ++ CloudFourTree20583.cuts ++ CloudFourTree34909.cuts ++ CloudFourTree31535.cuts ++ CloudFourTree34932.cuts ++ CloudFourTree18614.cuts ++ CloudFourTree15947.cuts ++ CloudFourTree19500.cuts ++ CloudFourTree12166.cuts ++ CloudFourTree17574.cuts ++ CloudFourTree17578.cuts ++ CloudFourTree12157.cuts ++ CloudFourTree12160.cuts ++ CloudFourTree28341.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append CloudFourTree36933.covers (CloudFourRegistrySupport.append CloudFourTree22925.covers (CloudFourRegistrySupport.append CloudFourTree14117.covers (CloudFourRegistrySupport.append CloudFourTree11414.covers (CloudFourRegistrySupport.append CloudFourTree36941.covers (CloudFourRegistrySupport.append CloudFourTree17582.covers (CloudFourRegistrySupport.append CloudFourTree36564.covers (CloudFourRegistrySupport.append CloudFourTree23217.covers (CloudFourRegistrySupport.append CloudFourTree23218.covers (CloudFourRegistrySupport.append CloudFourTree19490.covers (CloudFourRegistrySupport.append CloudFourTree19492.covers (CloudFourRegistrySupport.append CloudFourTree19493.covers (CloudFourRegistrySupport.append CloudFourTree19495.covers (CloudFourRegistrySupport.append CloudFourTree28283.covers (CloudFourRegistrySupport.append CloudFourTree18606.covers (CloudFourRegistrySupport.append CloudFourTree18609.covers (CloudFourRegistrySupport.append CloudFourTree17548.covers (CloudFourRegistrySupport.append CloudFourTree28291.covers (CloudFourRegistrySupport.append CloudFourTree17550.covers (CloudFourRegistrySupport.append CloudFourTree28300.covers (CloudFourRegistrySupport.append CloudFourTree21765.covers (CloudFourRegistrySupport.append CloudFourTree21766.covers (CloudFourRegistrySupport.append CloudFourTree19501.covers (CloudFourRegistrySupport.append CloudFourTree17551.covers (CloudFourRegistrySupport.append CloudFourTree33322.covers (CloudFourRegistrySupport.append CloudFourTree33323.covers (CloudFourRegistrySupport.append CloudFourTree31484.covers (CloudFourRegistrySupport.append CloudFourTree31477.covers (CloudFourRegistrySupport.append CloudFourTree18601.covers (CloudFourRegistrySupport.append CloudFourTree22851.covers (CloudFourRegistrySupport.append CloudFourTree21986.covers (CloudFourRegistrySupport.append CloudFourTree29880.covers (CloudFourRegistrySupport.append CloudFourTree10850.covers (CloudFourRegistrySupport.append CloudFourTree36986.covers (CloudFourRegistrySupport.append CloudFourTree28358.covers (CloudFourRegistrySupport.append CloudFourTree20583.covers (CloudFourRegistrySupport.append CloudFourTree34909.covers (CloudFourRegistrySupport.append CloudFourTree31535.covers (CloudFourRegistrySupport.append CloudFourTree34932.covers (CloudFourRegistrySupport.append CloudFourTree18614.covers (CloudFourRegistrySupport.append CloudFourTree15947.covers (CloudFourRegistrySupport.append CloudFourTree19500.covers (CloudFourRegistrySupport.append CloudFourTree12166.covers (CloudFourRegistrySupport.append CloudFourTree17574.covers (CloudFourRegistrySupport.append CloudFourTree17578.covers (CloudFourRegistrySupport.append CloudFourTree12157.covers (CloudFourRegistrySupport.append CloudFourTree12160.covers (CloudFourTree28341.covers)))))))))))))))))))))))))))))))))))))))))))))))
#print axioms covers
end FifthStrict.CloudFourRegistry0065
