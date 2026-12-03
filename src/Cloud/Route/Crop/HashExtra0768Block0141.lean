import Cloud.Route.Crop.HashScope0768
import Cloud.Route.Crop.AppliedLinksPart0768Block0141
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.HashExtra0768Block0141
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxes : List Box := [P768L27624S6O0.box,P768L27626S0O0.box,P768L27629S0O0.box,P768L27629S1O0.box,P768L27630S3O0.box,P768L27631S1O0.box,P768L27631S3O0.box,P768L27631S4O0.box,P768L27631S5O0.box,P768L27631S6O0.box,P768L27634S0O0.box,P768L27634S1O0.box,P768L27638S0O0.box,P768L27638S1O0.box,P768L27638S4O0.box,P768L27647S2O0.box]
theorem sound : CloudAdaptive.Sound stationaryView boxes := by
  intro b mem p w inside
  simp only [boxes, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases AppliedLinksPart0768Block0141.rowP768L27624S6O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0141.rowP768L27626S0O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0141.rowP768L27629S0O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0141.rowP768L27629S1O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0141.rowP768L27630S3O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0141.rowP768L27631S1O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0141.rowP768L27631S3O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0141.rowP768L27631S4O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0141.rowP768L27631S5O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0141.rowP768L27631S6O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0141.rowP768L27634S0O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0141.rowP768L27634S1O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0141.rowP768L27638S0O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0141.rowP768L27638S1O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0141.rowP768L27638S4O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0141.rowP768L27647S2O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
end FifthStrict.CloudRoute.Crop.HashExtra0768Block0141
