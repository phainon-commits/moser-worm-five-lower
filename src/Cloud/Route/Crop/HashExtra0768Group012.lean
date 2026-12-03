import Cloud.Route.Crop.HashExtra0768Block0192
import Cloud.Route.Crop.HashExtra0768Block0193
import Cloud.Route.Crop.HashExtra0768Block0194
import Cloud.Route.Crop.HashExtra0768Block0195
import Cloud.Route.Crop.HashExtra0768Block0196
import Cloud.Route.Crop.HashExtra0768Block0197
import Cloud.Route.Crop.HashExtra0768Block0198
import Cloud.Route.Crop.HashExtra0768Block0199
import Cloud.Route.Crop.HashExtra0768Block0200
import Cloud.Route.Crop.HashExtra0768Block0201
import Cloud.Route.Crop.HashExtra0768Block0202
import Cloud.Route.Crop.HashExtra0768Block0203
import Cloud.Route.Crop.HashExtra0768Block0204
import Cloud.Route.Crop.HashExtra0768Block0205
import Cloud.Route.Crop.HashExtra0768Block0206
import Cloud.Route.Crop.HashExtra0768Block0207
open WormCoverage WormCoverage.Historical.Upstream
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.HashExtra0768Group012
def boxes : List Box := HashExtra0768Block0192.boxes ++ HashExtra0768Block0193.boxes ++ HashExtra0768Block0194.boxes ++ HashExtra0768Block0195.boxes ++ HashExtra0768Block0196.boxes ++ HashExtra0768Block0197.boxes ++ HashExtra0768Block0198.boxes ++ HashExtra0768Block0199.boxes ++ HashExtra0768Block0200.boxes ++ HashExtra0768Block0201.boxes ++ HashExtra0768Block0202.boxes ++ HashExtra0768Block0203.boxes ++ HashExtra0768Block0204.boxes ++ HashExtra0768Block0205.boxes ++ HashExtra0768Block0206.boxes ++ HashExtra0768Block0207.boxes ++ []
theorem sound : CloudAdaptive.Sound stationaryView boxes := by
  unfold boxes
  apply CloudAdaptive.append_sound HashExtra0768Block0192.sound
  ·
    apply CloudAdaptive.append_sound HashExtra0768Block0193.sound
    ·
      apply CloudAdaptive.append_sound HashExtra0768Block0194.sound
      ·
        apply CloudAdaptive.append_sound HashExtra0768Block0195.sound
        ·
          apply CloudAdaptive.append_sound HashExtra0768Block0196.sound
          ·
            apply CloudAdaptive.append_sound HashExtra0768Block0197.sound
            ·
              apply CloudAdaptive.append_sound HashExtra0768Block0198.sound
              ·
                apply CloudAdaptive.append_sound HashExtra0768Block0199.sound
                ·
                  apply CloudAdaptive.append_sound HashExtra0768Block0200.sound
                  ·
                    apply CloudAdaptive.append_sound HashExtra0768Block0201.sound
                    ·
                      apply CloudAdaptive.append_sound HashExtra0768Block0202.sound
                      ·
                        apply CloudAdaptive.append_sound HashExtra0768Block0203.sound
                        ·
                          apply CloudAdaptive.append_sound HashExtra0768Block0204.sound
                          ·
                            apply CloudAdaptive.append_sound HashExtra0768Block0205.sound
                            ·
                              apply CloudAdaptive.append_sound HashExtra0768Block0206.sound
                              ·
                                apply CloudAdaptive.append_sound HashExtra0768Block0207.sound
                                ·
                                  exact CloudAdaptive.nil_sound _
end FifthStrict.CloudRoute.Crop.HashExtra0768Group012
