import Cloud.Middle.TailToMixed0992
import Cloud.Middle.TailToMixed0993
import Cloud.Middle.TailToMixed0994
import Cloud.Middle.TailToMixed0995
import Cloud.Middle.TailToMixed0996
import Cloud.Middle.TailToMixed0997
import Cloud.Middle.TailToMixed0998
import Cloud.Middle.TailToMixed0999
import Cloud.Middle.TailToMixed1000
import Cloud.Middle.TailToMixed1001
import Cloud.Middle.TailToMixed1002
import Cloud.Middle.TailToMixed1003
import Cloud.Middle.TailToMixed1004
import Cloud.Middle.TailToMixed1005
import Cloud.Middle.TailToMixed1006
import Cloud.Middle.TailToMixed1007
import Cloud.Middle.TailToMixed1008
import Cloud.Middle.TailToMixed1009
import Cloud.Middle.TailToMixed1010
import Cloud.Middle.TailToMixed1011
import Cloud.Middle.TailToMixed1012
import Cloud.Middle.TailToMixed1013
import Cloud.Middle.TailToMixed1014
import Cloud.Middle.TailToMixed1015
import Cloud.Middle.TailToMixed1016
import Cloud.Middle.TailToMixed1017
import Cloud.Middle.TailToMixed1018
import Cloud.Middle.TailToMixed1019
import Cloud.Middle.TailToMixed1020
import Cloud.Middle.TailToMixed1021
import Cloud.Middle.TailToMixed1022
import Cloud.Middle.TailToMixed1023
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixedGroup31
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 992 ≤ n) (hi : n < 1024)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : tailAdaptiveView.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.TailToMixed0992.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0993.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0994.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0995.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0996.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0997.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0998.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0999.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed1000.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed1001.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed1002.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed1003.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed1004.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed1005.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed1006.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed1007.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed1008.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed1009.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed1010.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed1011.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed1012.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed1013.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed1014.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed1015.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed1016.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed1017.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed1018.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed1019.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed1020.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed1021.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed1022.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed1023.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.TailToMixedGroup31
