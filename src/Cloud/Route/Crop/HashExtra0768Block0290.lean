import Cloud.Route.Crop.HashScope0768
import Cloud.Route.Crop.AppliedLinksPart0768Block0290
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.HashExtra0768Block0290
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxes : List Box := [P768L35876S1O0.box,P768L35876S2O0.box,P768L35876S3O0.box,P768L35876S4O0.box,P768L35880S21O0.box,P768L35887S7O0.box,P768L35888S14O0.box,P768L35893S0O0.box,P768L35896S14O0.box,P768L35896S15O0.box,P768L35896S16O0.box,P768L35896S20O0.box,P768L35896S21O0.box,P768L35901S16O0.box,P768L35901S17O0.box,P768L35916S3O0.box]
theorem sound : CloudAdaptive.Sound stationaryView boxes := by
  intro b mem p w inside
  simp only [boxes, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases AppliedLinksPart0768Block0290.rowP768L35876S1O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0290.rowP768L35876S2O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0290.rowP768L35876S3O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0290.rowP768L35876S4O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0290.rowP768L35880S21O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0290.rowP768L35887S7O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0290.rowP768L35888S14O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0290.rowP768L35893S0O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0290.rowP768L35896S14O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0290.rowP768L35896S15O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0290.rowP768L35896S16O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0290.rowP768L35896S20O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0290.rowP768L35896S21O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0290.rowP768L35901S16O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0290.rowP768L35901S17O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0290.rowP768L35916S3O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
end FifthStrict.CloudRoute.Crop.HashExtra0768Block0290
