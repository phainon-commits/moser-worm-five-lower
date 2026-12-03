import Cloud.Route.Crop.HashExtra0768Block0160
import Cloud.Route.Crop.HashExtra0768Block0161
import Cloud.Route.Crop.HashExtra0768Block0162
import Cloud.Route.Crop.HashExtra0768Block0163
import Cloud.Route.Crop.HashExtra0768Block0164
import Cloud.Route.Crop.HashExtra0768Block0165
import Cloud.Route.Crop.HashExtra0768Block0166
import Cloud.Route.Crop.HashExtra0768Block0167
import Cloud.Route.Crop.HashExtra0768Block0168
import Cloud.Route.Crop.HashExtra0768Block0169
import Cloud.Route.Crop.HashExtra0768Block0170
import Cloud.Route.Crop.HashExtra0768Block0171
import Cloud.Route.Crop.HashExtra0768Block0172
import Cloud.Route.Crop.HashExtra0768Block0173
import Cloud.Route.Crop.HashExtra0768Block0174
import Cloud.Route.Crop.HashExtra0768Block0175
open WormCoverage WormCoverage.Historical.Upstream
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.HashExtra0768Group010
def boxes : List Box := HashExtra0768Block0160.boxes ++ HashExtra0768Block0161.boxes ++ HashExtra0768Block0162.boxes ++ HashExtra0768Block0163.boxes ++ HashExtra0768Block0164.boxes ++ HashExtra0768Block0165.boxes ++ HashExtra0768Block0166.boxes ++ HashExtra0768Block0167.boxes ++ HashExtra0768Block0168.boxes ++ HashExtra0768Block0169.boxes ++ HashExtra0768Block0170.boxes ++ HashExtra0768Block0171.boxes ++ HashExtra0768Block0172.boxes ++ HashExtra0768Block0173.boxes ++ HashExtra0768Block0174.boxes ++ HashExtra0768Block0175.boxes ++ []
theorem sound : CloudAdaptive.Sound stationaryView boxes := by
  unfold boxes
  apply CloudAdaptive.append_sound HashExtra0768Block0160.sound
  ·
    apply CloudAdaptive.append_sound HashExtra0768Block0161.sound
    ·
      apply CloudAdaptive.append_sound HashExtra0768Block0162.sound
      ·
        apply CloudAdaptive.append_sound HashExtra0768Block0163.sound
        ·
          apply CloudAdaptive.append_sound HashExtra0768Block0164.sound
          ·
            apply CloudAdaptive.append_sound HashExtra0768Block0165.sound
            ·
              apply CloudAdaptive.append_sound HashExtra0768Block0166.sound
              ·
                apply CloudAdaptive.append_sound HashExtra0768Block0167.sound
                ·
                  apply CloudAdaptive.append_sound HashExtra0768Block0168.sound
                  ·
                    apply CloudAdaptive.append_sound HashExtra0768Block0169.sound
                    ·
                      apply CloudAdaptive.append_sound HashExtra0768Block0170.sound
                      ·
                        apply CloudAdaptive.append_sound HashExtra0768Block0171.sound
                        ·
                          apply CloudAdaptive.append_sound HashExtra0768Block0172.sound
                          ·
                            apply CloudAdaptive.append_sound HashExtra0768Block0173.sound
                            ·
                              apply CloudAdaptive.append_sound HashExtra0768Block0174.sound
                              ·
                                apply CloudAdaptive.append_sound HashExtra0768Block0175.sound
                                ·
                                  exact CloudAdaptive.nil_sound _
end FifthStrict.CloudRoute.Crop.HashExtra0768Group010
