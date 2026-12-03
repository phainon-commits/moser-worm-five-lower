import Cloud.Route.Crop.HashExtra0270Group000
import Cloud.Route.Crop.HashExtra0270Group001
import Cloud.Route.Crop.HashExtra0270Group002
import Cloud.Route.Crop.HashExtra0270Group003
import Cloud.Route.Crop.HashExtra0270Group004
open WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.HashPart0270
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def extra : List Box := HashExtra0270Group000.boxes ++ HashExtra0270Group001.boxes ++ HashExtra0270Group002.boxes ++ HashExtra0270Group003.boxes ++ HashExtra0270Group004.boxes ++ []
theorem extra_sound : CloudAdaptive.Sound stationaryView extra := by
  unfold extra
  apply CloudAdaptive.append_sound HashExtra0270Group000.sound
  ·
    apply CloudAdaptive.append_sound HashExtra0270Group001.sound
    ·
      apply CloudAdaptive.append_sound HashExtra0270Group002.sound
      ·
        apply CloudAdaptive.append_sound HashExtra0270Group003.sound
        ·
          apply CloudAdaptive.append_sound HashExtra0270Group004.sound
          ·
            exact CloudAdaptive.nil_sound _

/-- Hash-set membership checks each source box once against actual target or proved extra boxes. -/
theorem sourceCheck : Endpoint.boxesCheck (DirectRoute.table mixedView 270)
    (CloudAdaptive.commonBoxes (DirectRoute.table stationaryView 270) 270 ++ extra) = true := by native_decide

theorem partOK : CloudAdaptive.partOK mixedView stationaryView 270 :=
  CloudAdaptive.signed_part sourceCheck extra_sound
#print axioms partOK
end FifthStrict.CloudRoute.Crop.HashPart0270
