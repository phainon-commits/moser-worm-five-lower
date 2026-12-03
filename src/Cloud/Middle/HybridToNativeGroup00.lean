import Cloud.Middle.HybridToNative0000
import Cloud.Middle.HybridToNative0001
import Cloud.Middle.HybridToNative0002
import Cloud.Middle.HybridToNative0003
import Cloud.Middle.HybridToNative0004
import Cloud.Middle.HybridToNative0005
import Cloud.Middle.HybridToNative0006
import Cloud.Middle.HybridToNative0007
import Cloud.Middle.HybridToNative0008
import Cloud.Middle.HybridToNative0009
import Cloud.Middle.HybridToNative0010
import Cloud.Middle.HybridToNative0011
import Cloud.Middle.HybridToNative0012
import Cloud.Middle.HybridToNative0013
import Cloud.Middle.HybridToNative0014
import Cloud.Middle.HybridToNative0015
import Cloud.Middle.HybridToNative0016
import Cloud.Middle.HybridToNative0017
import Cloud.Middle.HybridToNative0018
import Cloud.Middle.HybridToNative0019
import Cloud.Middle.HybridToNative0020
import Cloud.Middle.HybridToNative0021
import Cloud.Middle.HybridToNative0022
import Cloud.Middle.HybridToNative0023
import Cloud.Middle.HybridToNative0024
import Cloud.Middle.HybridToNative0025
import Cloud.Middle.HybridToNative0026
import Cloud.Middle.HybridToNative0027
import Cloud.Middle.HybridToNative0028
import Cloud.Middle.HybridToNative0029
import Cloud.Middle.HybridToNative0030
import Cloud.Middle.HybridToNative0031
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNativeGroup00
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 0 ≤ n) (hi : n < 32)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : reachableHybrid id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.HybridToNative0000.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0001.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0002.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0003.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0004.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0005.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0006.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0007.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0008.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0009.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0010.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0011.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0012.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0013.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0014.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0015.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0016.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0017.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0018.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0019.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0020.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0021.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0022.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0023.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0024.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0025.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0026.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0027.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0028.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0029.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0030.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0031.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.HybridToNativeGroup00
