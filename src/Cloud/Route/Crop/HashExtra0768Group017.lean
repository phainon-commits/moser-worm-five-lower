import Cloud.Route.Crop.HashExtra0768Block0272
import Cloud.Route.Crop.HashExtra0768Block0273
import Cloud.Route.Crop.HashExtra0768Block0274
import Cloud.Route.Crop.HashExtra0768Block0275
import Cloud.Route.Crop.HashExtra0768Block0276
import Cloud.Route.Crop.HashExtra0768Block0277
import Cloud.Route.Crop.HashExtra0768Block0278
import Cloud.Route.Crop.HashExtra0768Block0279
import Cloud.Route.Crop.HashExtra0768Block0280
import Cloud.Route.Crop.HashExtra0768Block0281
import Cloud.Route.Crop.HashExtra0768Block0282
import Cloud.Route.Crop.HashExtra0768Block0283
import Cloud.Route.Crop.HashExtra0768Block0284
import Cloud.Route.Crop.HashExtra0768Block0285
import Cloud.Route.Crop.HashExtra0768Block0286
import Cloud.Route.Crop.HashExtra0768Block0287
open WormCoverage WormCoverage.Historical.Upstream
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.HashExtra0768Group017
def boxes : List Box := HashExtra0768Block0272.boxes ++ HashExtra0768Block0273.boxes ++ HashExtra0768Block0274.boxes ++ HashExtra0768Block0275.boxes ++ HashExtra0768Block0276.boxes ++ HashExtra0768Block0277.boxes ++ HashExtra0768Block0278.boxes ++ HashExtra0768Block0279.boxes ++ HashExtra0768Block0280.boxes ++ HashExtra0768Block0281.boxes ++ HashExtra0768Block0282.boxes ++ HashExtra0768Block0283.boxes ++ HashExtra0768Block0284.boxes ++ HashExtra0768Block0285.boxes ++ HashExtra0768Block0286.boxes ++ HashExtra0768Block0287.boxes ++ []
theorem sound : CloudAdaptive.Sound stationaryView boxes := by
  unfold boxes
  apply CloudAdaptive.append_sound HashExtra0768Block0272.sound
  ·
    apply CloudAdaptive.append_sound HashExtra0768Block0273.sound
    ·
      apply CloudAdaptive.append_sound HashExtra0768Block0274.sound
      ·
        apply CloudAdaptive.append_sound HashExtra0768Block0275.sound
        ·
          apply CloudAdaptive.append_sound HashExtra0768Block0276.sound
          ·
            apply CloudAdaptive.append_sound HashExtra0768Block0277.sound
            ·
              apply CloudAdaptive.append_sound HashExtra0768Block0278.sound
              ·
                apply CloudAdaptive.append_sound HashExtra0768Block0279.sound
                ·
                  apply CloudAdaptive.append_sound HashExtra0768Block0280.sound
                  ·
                    apply CloudAdaptive.append_sound HashExtra0768Block0281.sound
                    ·
                      apply CloudAdaptive.append_sound HashExtra0768Block0282.sound
                      ·
                        apply CloudAdaptive.append_sound HashExtra0768Block0283.sound
                        ·
                          apply CloudAdaptive.append_sound HashExtra0768Block0284.sound
                          ·
                            apply CloudAdaptive.append_sound HashExtra0768Block0285.sound
                            ·
                              apply CloudAdaptive.append_sound HashExtra0768Block0286.sound
                              ·
                                apply CloudAdaptive.append_sound HashExtra0768Block0287.sound
                                ·
                                  exact CloudAdaptive.nil_sound _
end FifthStrict.CloudRoute.Crop.HashExtra0768Group017
