import Cloud.Middle.NativeToFifth0992
import Cloud.Middle.NativeToFifth0993
import Cloud.Middle.NativeToFifth0994
import Cloud.Middle.NativeToFifth0995
import Cloud.Middle.NativeToFifth0996
import Cloud.Middle.NativeToFifth0997
import Cloud.Middle.NativeToFifth0998
import Cloud.Middle.NativeToFifth0999
import Cloud.Middle.NativeToFifth1000
import Cloud.Middle.NativeToFifth1001
import Cloud.Middle.NativeToFifth1002
import Cloud.Middle.NativeToFifth1003
import Cloud.Middle.NativeToFifth1004
import Cloud.Middle.NativeToFifth1005
import Cloud.Middle.NativeToFifth1006
import Cloud.Middle.NativeToFifth1007
import Cloud.Middle.NativeToFifth1008
import Cloud.Middle.NativeToFifth1009
import Cloud.Middle.NativeToFifth1010
import Cloud.Middle.NativeToFifth1011
import Cloud.Middle.NativeToFifth1012
import Cloud.Middle.NativeToFifth1013
import Cloud.Middle.NativeToFifth1014
import Cloud.Middle.NativeToFifth1015
import Cloud.Middle.NativeToFifth1016
import Cloud.Middle.NativeToFifth1017
import Cloud.Middle.NativeToFifth1018
import Cloud.Middle.NativeToFifth1019
import Cloud.Middle.NativeToFifth1020
import Cloud.Middle.NativeToFifth1021
import Cloud.Middle.NativeToFifth1022
import Cloud.Middle.NativeToFifth1023
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifthGroup31
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 992 ≤ n) (hi : n < 1024)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : native3View.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.NativeToFifth0992.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0993.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0994.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0995.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0996.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0997.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0998.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0999.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth1000.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth1001.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth1002.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth1003.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth1004.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth1005.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth1006.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth1007.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth1008.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth1009.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth1010.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth1011.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth1012.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth1013.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth1014.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth1015.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth1016.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth1017.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth1018.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth1019.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth1020.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth1021.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth1022.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth1023.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.NativeToFifthGroup31
