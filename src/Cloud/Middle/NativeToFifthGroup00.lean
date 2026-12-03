import Cloud.Middle.NativeToFifth0000
import Cloud.Middle.NativeToFifth0001
import Cloud.Middle.NativeToFifth0002
import Cloud.Middle.NativeToFifth0003
import Cloud.Middle.NativeToFifth0004
import Cloud.Middle.NativeToFifth0005
import Cloud.Middle.NativeToFifth0006
import Cloud.Middle.NativeToFifth0007
import Cloud.Middle.NativeToFifth0008
import Cloud.Middle.NativeToFifth0009
import Cloud.Middle.NativeToFifth0010
import Cloud.Middle.NativeToFifth0011
import Cloud.Middle.NativeToFifth0012
import Cloud.Middle.NativeToFifth0013
import Cloud.Middle.NativeToFifth0014
import Cloud.Middle.NativeToFifth0015
import Cloud.Middle.NativeToFifth0016
import Cloud.Middle.NativeToFifth0017
import Cloud.Middle.NativeToFifth0018
import Cloud.Middle.NativeToFifth0019
import Cloud.Middle.NativeToFifth0020
import Cloud.Middle.NativeToFifth0021
import Cloud.Middle.NativeToFifth0022
import Cloud.Middle.NativeToFifth0023
import Cloud.Middle.NativeToFifth0024
import Cloud.Middle.NativeToFifth0025
import Cloud.Middle.NativeToFifth0026
import Cloud.Middle.NativeToFifth0027
import Cloud.Middle.NativeToFifth0028
import Cloud.Middle.NativeToFifth0029
import Cloud.Middle.NativeToFifth0030
import Cloud.Middle.NativeToFifth0031
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifthGroup00
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 0 ≤ n) (hi : n < 32)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : native3View.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.NativeToFifth0000.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0001.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0002.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0003.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0004.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0005.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0006.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0007.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0008.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0009.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0010.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0011.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0012.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0013.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0014.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0015.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0016.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0017.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0018.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0019.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0020.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0021.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0022.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0023.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0024.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0025.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0026.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0027.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0028.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0029.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0030.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0031.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.NativeToFifthGroup00
