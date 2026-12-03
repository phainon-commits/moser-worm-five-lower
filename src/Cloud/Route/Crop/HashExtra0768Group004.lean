import Cloud.Route.Crop.HashExtra0768Block0064
import Cloud.Route.Crop.HashExtra0768Block0065
import Cloud.Route.Crop.HashExtra0768Block0066
import Cloud.Route.Crop.HashExtra0768Block0067
import Cloud.Route.Crop.HashExtra0768Block0068
import Cloud.Route.Crop.HashExtra0768Block0069
import Cloud.Route.Crop.HashExtra0768Block0070
import Cloud.Route.Crop.HashExtra0768Block0071
import Cloud.Route.Crop.HashExtra0768Block0072
import Cloud.Route.Crop.HashExtra0768Block0073
import Cloud.Route.Crop.HashExtra0768Block0074
import Cloud.Route.Crop.HashExtra0768Block0075
import Cloud.Route.Crop.HashExtra0768Block0076
import Cloud.Route.Crop.HashExtra0768Block0077
import Cloud.Route.Crop.HashExtra0768Block0078
import Cloud.Route.Crop.HashExtra0768Block0079
open WormCoverage WormCoverage.Historical.Upstream
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.HashExtra0768Group004
def boxes : List Box := HashExtra0768Block0064.boxes ++ HashExtra0768Block0065.boxes ++ HashExtra0768Block0066.boxes ++ HashExtra0768Block0067.boxes ++ HashExtra0768Block0068.boxes ++ HashExtra0768Block0069.boxes ++ HashExtra0768Block0070.boxes ++ HashExtra0768Block0071.boxes ++ HashExtra0768Block0072.boxes ++ HashExtra0768Block0073.boxes ++ HashExtra0768Block0074.boxes ++ HashExtra0768Block0075.boxes ++ HashExtra0768Block0076.boxes ++ HashExtra0768Block0077.boxes ++ HashExtra0768Block0078.boxes ++ HashExtra0768Block0079.boxes ++ []
theorem sound : CloudAdaptive.Sound stationaryView boxes := by
  unfold boxes
  apply CloudAdaptive.append_sound HashExtra0768Block0064.sound
  ·
    apply CloudAdaptive.append_sound HashExtra0768Block0065.sound
    ·
      apply CloudAdaptive.append_sound HashExtra0768Block0066.sound
      ·
        apply CloudAdaptive.append_sound HashExtra0768Block0067.sound
        ·
          apply CloudAdaptive.append_sound HashExtra0768Block0068.sound
          ·
            apply CloudAdaptive.append_sound HashExtra0768Block0069.sound
            ·
              apply CloudAdaptive.append_sound HashExtra0768Block0070.sound
              ·
                apply CloudAdaptive.append_sound HashExtra0768Block0071.sound
                ·
                  apply CloudAdaptive.append_sound HashExtra0768Block0072.sound
                  ·
                    apply CloudAdaptive.append_sound HashExtra0768Block0073.sound
                    ·
                      apply CloudAdaptive.append_sound HashExtra0768Block0074.sound
                      ·
                        apply CloudAdaptive.append_sound HashExtra0768Block0075.sound
                        ·
                          apply CloudAdaptive.append_sound HashExtra0768Block0076.sound
                          ·
                            apply CloudAdaptive.append_sound HashExtra0768Block0077.sound
                            ·
                              apply CloudAdaptive.append_sound HashExtra0768Block0078.sound
                              ·
                                apply CloudAdaptive.append_sound HashExtra0768Block0079.sound
                                ·
                                  exact CloudAdaptive.nil_sound _
end FifthStrict.CloudRoute.Crop.HashExtra0768Group004
