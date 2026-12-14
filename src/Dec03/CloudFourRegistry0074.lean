import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree23421
import Dec03.CloudFourTree23425
import Dec03.CloudFourTree23426
import Dec03.CloudFourTree23427
import Dec03.CloudFourTree23428
import Dec03.CloudFourTree23429
import Dec03.CloudFourTree23430
import Dec03.CloudFourTree23431
import Dec03.CloudFourTree23432
import Dec03.CloudFourTree23433
import Dec03.CloudFourTree23434
import Dec03.CloudFourTree23436
import Dec03.CloudFourTree23439
import Dec03.CloudFourTree23440
import Dec03.CloudFourTree23444
import Dec03.CloudFourTree23446
import Dec03.CloudFourTree23448
import Dec03.CloudFourTree23449
import Dec03.CloudFourTree23450
import Dec03.CloudFourTree23452
import Dec03.CloudFourTree23453
import Dec03.CloudFourTree23454
import Dec03.CloudFourTree23455
import Dec03.CloudFourTree23456
import Dec03.CloudFourTree23514
import Dec03.CloudFourTree23515
import Dec03.CloudFourTree23516
import Dec03.CloudFourTree23519
import Dec03.CloudFourTree23520
import Dec03.CloudFourTree23523
import Dec03.CloudFourTree23536
import Dec03.CloudFourTree23537
import Dec03.CloudFourTree23538
import Dec03.CloudFourTree23540
import Dec03.CloudFourTree23708
import Dec03.CloudFourTree23709
import Dec03.CloudFourTree23710
import Dec03.CloudFourTree23711
import Dec03.CloudFourTree23712
import Dec03.CloudFourTree23713
import Dec03.CloudFourTree23714
import Dec03.CloudFourTree23716
import Dec03.CloudFourTree23717
import Dec03.CloudFourTree23718
import Dec03.CloudFourTree23719
import Dec03.CloudFourTree23760
import Dec03.CloudFourTree23761
import Dec03.CloudFourTree35442
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0074
def cuts : List Cut := CloudFourTree23421.cuts ++ CloudFourTree23425.cuts ++ CloudFourTree23426.cuts ++ CloudFourTree23427.cuts ++ CloudFourTree23428.cuts ++ CloudFourTree23429.cuts ++ CloudFourTree23430.cuts ++ CloudFourTree23431.cuts ++ CloudFourTree23432.cuts ++ CloudFourTree23433.cuts ++ CloudFourTree23434.cuts ++ CloudFourTree23436.cuts ++ CloudFourTree23439.cuts ++ CloudFourTree23440.cuts ++ CloudFourTree23444.cuts ++ CloudFourTree23446.cuts ++ CloudFourTree23448.cuts ++ CloudFourTree23449.cuts ++ CloudFourTree23450.cuts ++ CloudFourTree23452.cuts ++ CloudFourTree23453.cuts ++ CloudFourTree23454.cuts ++ CloudFourTree23455.cuts ++ CloudFourTree23456.cuts ++ CloudFourTree23514.cuts ++ CloudFourTree23515.cuts ++ CloudFourTree23516.cuts ++ CloudFourTree23519.cuts ++ CloudFourTree23520.cuts ++ CloudFourTree23523.cuts ++ CloudFourTree23536.cuts ++ CloudFourTree23537.cuts ++ CloudFourTree23538.cuts ++ CloudFourTree23540.cuts ++ CloudFourTree23708.cuts ++ CloudFourTree23709.cuts ++ CloudFourTree23710.cuts ++ CloudFourTree23711.cuts ++ CloudFourTree23712.cuts ++ CloudFourTree23713.cuts ++ CloudFourTree23714.cuts ++ CloudFourTree23716.cuts ++ CloudFourTree23717.cuts ++ CloudFourTree23718.cuts ++ CloudFourTree23719.cuts ++ CloudFourTree23760.cuts ++ CloudFourTree23761.cuts ++ CloudFourTree35442.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourTree23421.covers) CloudFourTree23425.covers) CloudFourTree23426.covers) CloudFourTree23427.covers) CloudFourTree23428.covers) CloudFourTree23429.covers) CloudFourTree23430.covers) CloudFourTree23431.covers) CloudFourTree23432.covers) CloudFourTree23433.covers) CloudFourTree23434.covers) CloudFourTree23436.covers) CloudFourTree23439.covers) CloudFourTree23440.covers) CloudFourTree23444.covers) CloudFourTree23446.covers) CloudFourTree23448.covers) CloudFourTree23449.covers) CloudFourTree23450.covers) CloudFourTree23452.covers) CloudFourTree23453.covers) CloudFourTree23454.covers) CloudFourTree23455.covers) CloudFourTree23456.covers) CloudFourTree23514.covers) CloudFourTree23515.covers) CloudFourTree23516.covers) CloudFourTree23519.covers) CloudFourTree23520.covers) CloudFourTree23523.covers) CloudFourTree23536.covers) CloudFourTree23537.covers) CloudFourTree23538.covers) CloudFourTree23540.covers) CloudFourTree23708.covers) CloudFourTree23709.covers) CloudFourTree23710.covers) CloudFourTree23711.covers) CloudFourTree23712.covers) CloudFourTree23713.covers) CloudFourTree23714.covers) CloudFourTree23716.covers) CloudFourTree23717.covers) CloudFourTree23718.covers) CloudFourTree23719.covers) CloudFourTree23760.covers) CloudFourTree23761.covers) CloudFourTree35442.covers
#print axioms covers
end FifthStrict.CloudFourRegistry0074
