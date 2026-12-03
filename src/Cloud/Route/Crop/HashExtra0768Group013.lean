import Cloud.Route.Crop.HashExtra0768Block0208
import Cloud.Route.Crop.HashExtra0768Block0209
import Cloud.Route.Crop.HashExtra0768Block0210
import Cloud.Route.Crop.HashExtra0768Block0211
import Cloud.Route.Crop.HashExtra0768Block0212
import Cloud.Route.Crop.HashExtra0768Block0213
import Cloud.Route.Crop.HashExtra0768Block0214
import Cloud.Route.Crop.HashExtra0768Block0215
import Cloud.Route.Crop.HashExtra0768Block0216
import Cloud.Route.Crop.HashExtra0768Block0217
import Cloud.Route.Crop.HashExtra0768Block0218
import Cloud.Route.Crop.HashExtra0768Block0219
import Cloud.Route.Crop.HashExtra0768Block0220
import Cloud.Route.Crop.HashExtra0768Block0221
import Cloud.Route.Crop.HashExtra0768Block0222
import Cloud.Route.Crop.HashExtra0768Block0223
open WormCoverage WormCoverage.Historical.Upstream
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.HashExtra0768Group013
def boxes : List Box := HashExtra0768Block0208.boxes ++ HashExtra0768Block0209.boxes ++ HashExtra0768Block0210.boxes ++ HashExtra0768Block0211.boxes ++ HashExtra0768Block0212.boxes ++ HashExtra0768Block0213.boxes ++ HashExtra0768Block0214.boxes ++ HashExtra0768Block0215.boxes ++ HashExtra0768Block0216.boxes ++ HashExtra0768Block0217.boxes ++ HashExtra0768Block0218.boxes ++ HashExtra0768Block0219.boxes ++ HashExtra0768Block0220.boxes ++ HashExtra0768Block0221.boxes ++ HashExtra0768Block0222.boxes ++ HashExtra0768Block0223.boxes ++ []
theorem sound : CloudAdaptive.Sound stationaryView boxes := by
  unfold boxes
  apply CloudAdaptive.append_sound HashExtra0768Block0208.sound
  ·
    apply CloudAdaptive.append_sound HashExtra0768Block0209.sound
    ·
      apply CloudAdaptive.append_sound HashExtra0768Block0210.sound
      ·
        apply CloudAdaptive.append_sound HashExtra0768Block0211.sound
        ·
          apply CloudAdaptive.append_sound HashExtra0768Block0212.sound
          ·
            apply CloudAdaptive.append_sound HashExtra0768Block0213.sound
            ·
              apply CloudAdaptive.append_sound HashExtra0768Block0214.sound
              ·
                apply CloudAdaptive.append_sound HashExtra0768Block0215.sound
                ·
                  apply CloudAdaptive.append_sound HashExtra0768Block0216.sound
                  ·
                    apply CloudAdaptive.append_sound HashExtra0768Block0217.sound
                    ·
                      apply CloudAdaptive.append_sound HashExtra0768Block0218.sound
                      ·
                        apply CloudAdaptive.append_sound HashExtra0768Block0219.sound
                        ·
                          apply CloudAdaptive.append_sound HashExtra0768Block0220.sound
                          ·
                            apply CloudAdaptive.append_sound HashExtra0768Block0221.sound
                            ·
                              apply CloudAdaptive.append_sound HashExtra0768Block0222.sound
                              ·
                                apply CloudAdaptive.append_sound HashExtra0768Block0223.sound
                                ·
                                  exact CloudAdaptive.nil_sound _
end FifthStrict.CloudRoute.Crop.HashExtra0768Group013
