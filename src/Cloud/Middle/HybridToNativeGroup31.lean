import Cloud.Middle.HybridToNative0992
import Cloud.Middle.HybridToNative0993
import Cloud.Middle.HybridToNative0994
import Cloud.Middle.HybridToNative0995
import Cloud.Middle.HybridToNative0996
import Cloud.Middle.HybridToNative0997
import Cloud.Middle.HybridToNative0998
import Cloud.Middle.HybridToNative0999
import Cloud.Middle.HybridToNative1000
import Cloud.Middle.HybridToNative1001
import Cloud.Middle.HybridToNative1002
import Cloud.Middle.HybridToNative1003
import Cloud.Middle.HybridToNative1004
import Cloud.Middle.HybridToNative1005
import Cloud.Middle.HybridToNative1006
import Cloud.Middle.HybridToNative1007
import Cloud.Middle.HybridToNative1008
import Cloud.Middle.HybridToNative1009
import Cloud.Middle.HybridToNative1010
import Cloud.Middle.HybridToNative1011
import Cloud.Middle.HybridToNative1012
import Cloud.Middle.HybridToNative1013
import Cloud.Middle.HybridToNative1014
import Cloud.Middle.HybridToNative1015
import Cloud.Middle.HybridToNative1016
import Cloud.Middle.HybridToNative1017
import Cloud.Middle.HybridToNative1018
import Cloud.Middle.HybridToNative1019
import Cloud.Middle.HybridToNative1020
import Cloud.Middle.HybridToNative1021
import Cloud.Middle.HybridToNative1022
import Cloud.Middle.HybridToNative1023
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNativeGroup31
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 992 ≤ n) (hi : n < 1024)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : reachableHybrid id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.HybridToNative0992.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0993.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0994.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0995.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0996.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0997.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0998.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0999.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative1000.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative1001.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative1002.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative1003.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative1004.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative1005.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative1006.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative1007.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative1008.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative1009.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative1010.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative1011.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative1012.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative1013.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative1014.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative1015.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative1016.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative1017.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative1018.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative1019.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative1020.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative1021.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative1022.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative1023.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.HybridToNativeGroup31
