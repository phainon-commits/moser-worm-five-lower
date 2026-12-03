import Cloud.Route.Crop.HashExtra0768Block0128
import Cloud.Route.Crop.HashExtra0768Block0129
import Cloud.Route.Crop.HashExtra0768Block0130
import Cloud.Route.Crop.HashExtra0768Block0131
import Cloud.Route.Crop.HashExtra0768Block0132
import Cloud.Route.Crop.HashExtra0768Block0133
import Cloud.Route.Crop.HashExtra0768Block0134
import Cloud.Route.Crop.HashExtra0768Block0135
import Cloud.Route.Crop.HashExtra0768Block0136
import Cloud.Route.Crop.HashExtra0768Block0137
import Cloud.Route.Crop.HashExtra0768Block0138
import Cloud.Route.Crop.HashExtra0768Block0139
import Cloud.Route.Crop.HashExtra0768Block0140
import Cloud.Route.Crop.HashExtra0768Block0141
import Cloud.Route.Crop.HashExtra0768Block0142
import Cloud.Route.Crop.HashExtra0768Block0143
open WormCoverage WormCoverage.Historical.Upstream
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.HashExtra0768Group008
def boxes : List Box := HashExtra0768Block0128.boxes ++ HashExtra0768Block0129.boxes ++ HashExtra0768Block0130.boxes ++ HashExtra0768Block0131.boxes ++ HashExtra0768Block0132.boxes ++ HashExtra0768Block0133.boxes ++ HashExtra0768Block0134.boxes ++ HashExtra0768Block0135.boxes ++ HashExtra0768Block0136.boxes ++ HashExtra0768Block0137.boxes ++ HashExtra0768Block0138.boxes ++ HashExtra0768Block0139.boxes ++ HashExtra0768Block0140.boxes ++ HashExtra0768Block0141.boxes ++ HashExtra0768Block0142.boxes ++ HashExtra0768Block0143.boxes ++ []
theorem sound : CloudAdaptive.Sound stationaryView boxes := by
  unfold boxes
  apply CloudAdaptive.append_sound HashExtra0768Block0128.sound
  ·
    apply CloudAdaptive.append_sound HashExtra0768Block0129.sound
    ·
      apply CloudAdaptive.append_sound HashExtra0768Block0130.sound
      ·
        apply CloudAdaptive.append_sound HashExtra0768Block0131.sound
        ·
          apply CloudAdaptive.append_sound HashExtra0768Block0132.sound
          ·
            apply CloudAdaptive.append_sound HashExtra0768Block0133.sound
            ·
              apply CloudAdaptive.append_sound HashExtra0768Block0134.sound
              ·
                apply CloudAdaptive.append_sound HashExtra0768Block0135.sound
                ·
                  apply CloudAdaptive.append_sound HashExtra0768Block0136.sound
                  ·
                    apply CloudAdaptive.append_sound HashExtra0768Block0137.sound
                    ·
                      apply CloudAdaptive.append_sound HashExtra0768Block0138.sound
                      ·
                        apply CloudAdaptive.append_sound HashExtra0768Block0139.sound
                        ·
                          apply CloudAdaptive.append_sound HashExtra0768Block0140.sound
                          ·
                            apply CloudAdaptive.append_sound HashExtra0768Block0141.sound
                            ·
                              apply CloudAdaptive.append_sound HashExtra0768Block0142.sound
                              ·
                                apply CloudAdaptive.append_sound HashExtra0768Block0143.sound
                                ·
                                  exact CloudAdaptive.nil_sound _
end FifthStrict.CloudRoute.Crop.HashExtra0768Group008
