import Cloud.Route.Crop.HashExtra0768Group000
import Cloud.Route.Crop.HashExtra0768Group001
import Cloud.Route.Crop.HashExtra0768Group002
import Cloud.Route.Crop.HashExtra0768Group003
import Cloud.Route.Crop.HashExtra0768Group004
import Cloud.Route.Crop.HashExtra0768Group005
import Cloud.Route.Crop.HashExtra0768Group006
import Cloud.Route.Crop.HashExtra0768Group007
import Cloud.Route.Crop.HashExtra0768Group008
import Cloud.Route.Crop.HashExtra0768Group009
import Cloud.Route.Crop.HashExtra0768Group010
import Cloud.Route.Crop.HashExtra0768Group011
import Cloud.Route.Crop.HashExtra0768Group012
import Cloud.Route.Crop.HashExtra0768Group013
import Cloud.Route.Crop.HashExtra0768Group014
import Cloud.Route.Crop.HashExtra0768Group015
import Cloud.Route.Crop.HashExtra0768Group016
import Cloud.Route.Crop.HashExtra0768Group017
import Cloud.Route.Crop.HashExtra0768Group018
open WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.HashPart0768
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def extra : List Box := HashExtra0768Group000.boxes ++ HashExtra0768Group001.boxes ++ HashExtra0768Group002.boxes ++ HashExtra0768Group003.boxes ++ HashExtra0768Group004.boxes ++ HashExtra0768Group005.boxes ++ HashExtra0768Group006.boxes ++ HashExtra0768Group007.boxes ++ HashExtra0768Group008.boxes ++ HashExtra0768Group009.boxes ++ HashExtra0768Group010.boxes ++ HashExtra0768Group011.boxes ++ HashExtra0768Group012.boxes ++ HashExtra0768Group013.boxes ++ HashExtra0768Group014.boxes ++ HashExtra0768Group015.boxes ++ HashExtra0768Group016.boxes ++ HashExtra0768Group017.boxes ++ HashExtra0768Group018.boxes ++ []
theorem extra_sound : CloudAdaptive.Sound stationaryView extra := by
  unfold extra
  apply CloudAdaptive.append_sound HashExtra0768Group000.sound
  ·
    apply CloudAdaptive.append_sound HashExtra0768Group001.sound
    ·
      apply CloudAdaptive.append_sound HashExtra0768Group002.sound
      ·
        apply CloudAdaptive.append_sound HashExtra0768Group003.sound
        ·
          apply CloudAdaptive.append_sound HashExtra0768Group004.sound
          ·
            apply CloudAdaptive.append_sound HashExtra0768Group005.sound
            ·
              apply CloudAdaptive.append_sound HashExtra0768Group006.sound
              ·
                apply CloudAdaptive.append_sound HashExtra0768Group007.sound
                ·
                  apply CloudAdaptive.append_sound HashExtra0768Group008.sound
                  ·
                    apply CloudAdaptive.append_sound HashExtra0768Group009.sound
                    ·
                      apply CloudAdaptive.append_sound HashExtra0768Group010.sound
                      ·
                        apply CloudAdaptive.append_sound HashExtra0768Group011.sound
                        ·
                          apply CloudAdaptive.append_sound HashExtra0768Group012.sound
                          ·
                            apply CloudAdaptive.append_sound HashExtra0768Group013.sound
                            ·
                              apply CloudAdaptive.append_sound HashExtra0768Group014.sound
                              ·
                                apply CloudAdaptive.append_sound HashExtra0768Group015.sound
                                ·
                                  apply CloudAdaptive.append_sound HashExtra0768Group016.sound
                                  ·
                                    apply CloudAdaptive.append_sound HashExtra0768Group017.sound
                                    ·
                                      apply CloudAdaptive.append_sound HashExtra0768Group018.sound
                                      ·
                                        exact CloudAdaptive.nil_sound _

/-- Hash-set membership checks each source box once against actual target or proved extra boxes. -/
theorem sourceCheck : Endpoint.boxesCheck (DirectRoute.table mixedView 768)
    (CloudAdaptive.commonBoxes (DirectRoute.table stationaryView 768) 768 ++ extra) = true := by native_decide

theorem partOK : CloudAdaptive.partOK mixedView stationaryView 768 :=
  CloudAdaptive.signed_part sourceCheck extra_sound
#print axioms partOK
end FifthStrict.CloudRoute.Crop.HashPart0768
