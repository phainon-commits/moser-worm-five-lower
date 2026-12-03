import Cloud.Route.Crop.HashScope0270
import Cloud.Route.Crop.AppliedLinksPart0270Block0046
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.HashExtra0270Block0046
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxes : List Box := [P270L9989S10O0.box,P270L9991S1O0.box,P270L9991S5O0.box,P270L10013S4O0.box,P270L10013S5O0.box,P270L10013S7O0.box,P270L10013S8O0.box,P270L10062S0O0.box,P270L10062S1O0.box,P270L10062S4O0.box,P270L10062S5O0.box,P270L10062S8O0.box,P270L10064S1O0.box,P270L10064S5O0.box,P270L10064S8O0.box,P270L10064S10O0.box]
theorem sound : CloudAdaptive.Sound stationaryView boxes := by
  intro b mem p w inside
  simp only [boxes, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases AppliedLinksPart0270Block0046.rowP270L9989S10O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0046.rowP270L9991S1O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0046.rowP270L9991S5O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0046.rowP270L10013S4O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0046.rowP270L10013S5O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0046.rowP270L10013S7O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0046.rowP270L10013S8O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0046.rowP270L10062S0O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0046.rowP270L10062S1O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0046.rowP270L10062S4O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0046.rowP270L10062S5O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0046.rowP270L10062S8O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0046.rowP270L10064S1O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0046.rowP270L10064S5O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0046.rowP270L10064S8O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0046.rowP270L10064S10O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
end FifthStrict.CloudRoute.Crop.HashExtra0270Block0046
