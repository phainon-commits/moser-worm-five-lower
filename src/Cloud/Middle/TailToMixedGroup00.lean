import Cloud.Middle.TailToMixed0000
import Cloud.Middle.TailToMixed0001
import Cloud.Middle.TailToMixed0002
import Cloud.Middle.TailToMixed0003
import Cloud.Middle.TailToMixed0004
import Cloud.Middle.TailToMixed0005
import Cloud.Middle.TailToMixed0006
import Cloud.Middle.TailToMixed0007
import Cloud.Middle.TailToMixed0008
import Cloud.Middle.TailToMixed0009
import Cloud.Middle.TailToMixed0010
import Cloud.Middle.TailToMixed0011
import Cloud.Middle.TailToMixed0012
import Cloud.Middle.TailToMixed0013
import Cloud.Middle.TailToMixed0014
import Cloud.Middle.TailToMixed0015
import Cloud.Middle.TailToMixed0016
import Cloud.Middle.TailToMixed0017
import Cloud.Middle.TailToMixed0018
import Cloud.Middle.TailToMixed0019
import Cloud.Middle.TailToMixed0020
import Cloud.Middle.TailToMixed0021
import Cloud.Middle.TailToMixed0022
import Cloud.Middle.TailToMixed0023
import Cloud.Middle.TailToMixed0024
import Cloud.Middle.TailToMixed0025
import Cloud.Middle.TailToMixed0026
import Cloud.Middle.TailToMixed0027
import Cloud.Middle.TailToMixed0028
import Cloud.Middle.TailToMixed0029
import Cloud.Middle.TailToMixed0030
import Cloud.Middle.TailToMixed0031
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixedGroup00
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 0 ≤ n) (hi : n < 32)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : tailAdaptiveView.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.TailToMixed0000.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0001.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0002.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0003.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0004.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0005.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0006.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0007.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0008.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0009.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0010.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0011.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0012.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0013.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0014.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0015.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0016.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0017.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0018.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0019.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0020.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0021.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0022.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0023.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0024.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0025.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0026.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0027.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0028.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0029.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0030.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0031.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.TailToMixedGroup00
