import Cloud.Route.Crop.HashScope0768
import Cloud.Route.Crop.AppliedLinksPart0768Block0092
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.HashExtra0768Block0092
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxes : List Box := [P768L27339S2O0.box,P768L27339S3O0.box,P768L27339S4O0.box,P768L27339S5O0.box,P768L27339S6O0.box,P768L27354S0O0.box,P768L27354S1O0.box,P768L27354S2O0.box,P768L27354S3O0.box,P768L27354S4O0.box,P768L27354S5O0.box,P768L27354S6O0.box,P768L27354S7O0.box,P768L27356S0O0.box,P768L27356S1O0.box,P768L27356S2O0.box]
theorem sound : CloudAdaptive.Sound stationaryView boxes := by
  intro b mem p w inside
  simp only [boxes, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases AppliedLinksPart0768Block0092.rowP768L27339S2O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0092.rowP768L27339S3O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0092.rowP768L27339S4O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0092.rowP768L27339S5O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0092.rowP768L27339S6O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0092.rowP768L27354S0O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0092.rowP768L27354S1O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0092.rowP768L27354S2O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0092.rowP768L27354S3O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0092.rowP768L27354S4O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0092.rowP768L27354S5O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0092.rowP768L27354S6O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0092.rowP768L27354S7O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0092.rowP768L27356S0O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0092.rowP768L27356S1O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0092.rowP768L27356S2O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
end FifthStrict.CloudRoute.Crop.HashExtra0768Block0092
