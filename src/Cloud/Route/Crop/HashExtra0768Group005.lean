import Cloud.Route.Crop.HashExtra0768Block0080
import Cloud.Route.Crop.HashExtra0768Block0081
import Cloud.Route.Crop.HashExtra0768Block0082
import Cloud.Route.Crop.HashExtra0768Block0083
import Cloud.Route.Crop.HashExtra0768Block0084
import Cloud.Route.Crop.HashExtra0768Block0085
import Cloud.Route.Crop.HashExtra0768Block0086
import Cloud.Route.Crop.HashExtra0768Block0087
import Cloud.Route.Crop.HashExtra0768Block0088
import Cloud.Route.Crop.HashExtra0768Block0089
import Cloud.Route.Crop.HashExtra0768Block0090
import Cloud.Route.Crop.HashExtra0768Block0091
import Cloud.Route.Crop.HashExtra0768Block0092
import Cloud.Route.Crop.HashExtra0768Block0093
import Cloud.Route.Crop.HashExtra0768Block0094
import Cloud.Route.Crop.HashExtra0768Block0095
open WormCoverage WormCoverage.Historical.Upstream
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.HashExtra0768Group005
def boxes : List Box := HashExtra0768Block0080.boxes ++ HashExtra0768Block0081.boxes ++ HashExtra0768Block0082.boxes ++ HashExtra0768Block0083.boxes ++ HashExtra0768Block0084.boxes ++ HashExtra0768Block0085.boxes ++ HashExtra0768Block0086.boxes ++ HashExtra0768Block0087.boxes ++ HashExtra0768Block0088.boxes ++ HashExtra0768Block0089.boxes ++ HashExtra0768Block0090.boxes ++ HashExtra0768Block0091.boxes ++ HashExtra0768Block0092.boxes ++ HashExtra0768Block0093.boxes ++ HashExtra0768Block0094.boxes ++ HashExtra0768Block0095.boxes ++ []
theorem sound : CloudAdaptive.Sound stationaryView boxes := by
  unfold boxes
  apply CloudAdaptive.append_sound HashExtra0768Block0080.sound
  ·
    apply CloudAdaptive.append_sound HashExtra0768Block0081.sound
    ·
      apply CloudAdaptive.append_sound HashExtra0768Block0082.sound
      ·
        apply CloudAdaptive.append_sound HashExtra0768Block0083.sound
        ·
          apply CloudAdaptive.append_sound HashExtra0768Block0084.sound
          ·
            apply CloudAdaptive.append_sound HashExtra0768Block0085.sound
            ·
              apply CloudAdaptive.append_sound HashExtra0768Block0086.sound
              ·
                apply CloudAdaptive.append_sound HashExtra0768Block0087.sound
                ·
                  apply CloudAdaptive.append_sound HashExtra0768Block0088.sound
                  ·
                    apply CloudAdaptive.append_sound HashExtra0768Block0089.sound
                    ·
                      apply CloudAdaptive.append_sound HashExtra0768Block0090.sound
                      ·
                        apply CloudAdaptive.append_sound HashExtra0768Block0091.sound
                        ·
                          apply CloudAdaptive.append_sound HashExtra0768Block0092.sound
                          ·
                            apply CloudAdaptive.append_sound HashExtra0768Block0093.sound
                            ·
                              apply CloudAdaptive.append_sound HashExtra0768Block0094.sound
                              ·
                                apply CloudAdaptive.append_sound HashExtra0768Block0095.sound
                                ·
                                  exact CloudAdaptive.nil_sound _
end FifthStrict.CloudRoute.Crop.HashExtra0768Group005
